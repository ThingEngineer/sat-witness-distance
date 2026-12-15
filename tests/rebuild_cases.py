"""Register and arithmetic tests. Run after lean --run RebuildCases.lean >listing."""
from pathlib import Path
from ast import parse, FunctionDef, Module
# Reuse only the earlier interpreter, field codec and gate decoder.
root = Path(__file__).resolve().parent
src = parse((root/'start_cases.py').read_text())
exec(compile(Module([f for f in src.body if isinstance(f,FunctionDef) and
    f.name in {'ops','check','binary','frame','interp','key','decode','code','record'}],[]),
    'start_cases.py','exec'))
prog=ops(Path('listing').read_text().split()[2:])
check(len(prog)==5797,'listing size')
def digits(i):
    return binary(key(i))[::-1]
def stream(ids):
    return ''.join(frame(binary(key(i))) for i in ids)
def marks(n):
    return '1'*n+'0'
def reference(w,b):
    gs=[]
    rem=[w]*w
    i=w+2
    quotient=[]
    for x in reversed(range(w)):
        shifted=[x]+rem[:-1]
        diff=[]
        carry=w+1
        for j,v in enumerate(shifted):
            y=w+((b>>j)&1)
            for u,z,t,px,py in [(v,y,'0110',1,0),(i,carry,'0110',1,1),
                       (v,y,'1000',1,0),(i,carry,'1000',1,1),(i+2,i+3,'1110',1,1)]:
                gs.append(record(4,code(u,px),code(z,py),code(len(gs)+w+2),t))
            diff.append(i+1)
            carry=i+4
            i+=5
        quotient.insert(0,carry)
        rem=[]
        for u,v in zip(diff,shifted):
            gs.extend([record(4,code(carry),code(u),code(i),'1000'),
                       record(4,code(carry,False),code(v),code(i+1),'1000'),
                       record(4,code(i),code(i+1),code(i+2),'1110')])
            rem.append(i+2)
            i+=3
    return ''.join(gs[::-1]),quotient,rem,i

def word(i):
    return binary(2*i)
def sig(a):
    return str(int(a>=0))+frame(word(a if a>=0 else -a-1))
def auxstream(xs):
    return ''.join(map(sig,xs))
def record4(kind,*args):
    return '1'+''.join(frame(word(x if x>=0 else -x-1)) for x in args)+''.join(str(int(x>=0)) for x in args)+kind
def model(sel,xs,i):
    gs=[]
    while len(xs)>1:
        layer=[]
        for x,y in zip(xs[::2],xs[1::2]):
            gs.append(record4('111110',x,y,0,i))
            if sel:
                gs.extend([record4('110',-1-x,-1-y,-1,0),record4('110',x,y,0,0)])
            layer.append(i)
            i+=1
        xs=layer
    return ''.join(gs[::-1]),xs,i
def lookup(h,data,i,addr,g):
    n=1<<h
    xs=list(range(i,n+i))
    decls=[record4('0',x,0,0,0) for x in xs]
    gs,top,new=model(True,xs,i+n)
    p=top[0]
    z=record4('110',p,-1,-1,0)+record4('110',-1-p,0,0,0)+gs+''.join(decls[::-1])+g
    outputs=[]
    for table in (list(range(n)),data):
        for j in range(h):
            shifted=[x if k<len(table) and table[k]>>j&1 else -1 for k,x in enumerate(xs)]
            gs,top,new=model(False,shifted,new)
            z=gs+z
            outputs=top+outputs
    def emit(tag,keys):
        return '1'+''.join(frame(binary(k)) for k in keys)+'1111'+tag
    fresh=[]
    for j in range(h):
        left=outputs[2*h-1-j]
        right=outputs[h-1-j]
        check(min(left,right)>0,'root')
        z=emit('1110',[0,key(addr[j]),2*left,0])+z
        z=emit('0',[key(new),0,0,0])+z
        z=emit('1110',[0,key(new),2*right,0])+z
        fresh.insert(0,new)
        new+=1

    return z,new,fresh[::-1]

def bypass(w,b,t,i,body):
    z=w
    gates=[]
    def gate(x,y,table):
        nonlocal i
        gates.append(record(4,x,y,code(i),table))
        i+=1
        return code(i-1)
    def plus(xs,v,sub):
        carry=code(z+int(sub))
        ys=[]
        for j,x in enumerate(xs):
            y=code(z+((v>>j)&1),not sub)
            m=gate(x,y,'0110')
            ys.append(gate(m,carry,'0110'))
            carry=gate(gate(x,y,'1000'),gate(m,carry,'1000'),'1110')
        return ys,carry
    diff,c=plus(list(map(code,range(w))),b,True)
    sums,_=plus(diff,t,False)
    outs=[]
    for j,x in enumerate(sums):
        gate(gate(c,x,'1000'),gate((c[0],0),code(body[j]),'1000'),'1110')
        outs.append(i-1)
    return ''.join(reversed(gates)),i,outs

def run(w,j,q,ys,P,trace=None):
    b=lambda x: binary(x)[::-1]
    v=''.join('1'+frame(binary(x)) for x in ys)+'0'
    i=w+2
    g='0110'*i
    xs=stream(reversed(range(w)))
    tail=['00','1011','0']
    a=['']*32+tail
    a[4]=b(q)
    a[10:12]=[v,marks(j)]
    a[14:18]=[g,digits(i),digits(w),digits(w+1)]
    a[21:23]=[xs,marks(w-1)]
    res,pc,n,stop=interp(P,a,trace=trace,limit=20000000)
    check(pc==len(P) and stop is None,'exit')
    target,quo,rem,end=reference(w,len(ys))
    tape,new,low=lookup(j,ys,end,rem,target+g)
    out=['']*32+tail
    add,last,outs=bypass(w,q*len(ys),q<<j,new,low+quo[:w-j])
    out[11]=marks(j)
    out[14:18]=[add+tape,digits(last),digits(w),digits(w+1)]
    out[21:23]=[stream(outs[::-1]),marks(w-1)]
    return res,out,n

steps=fixtures=0
for w in [1,2,3,5,7,10]:
    for j in range(min(w,5)+1):
        for q,ys in [(0,[]),(1,[0]),(2,[0]),(2**66+5,list(range(1<<j))[::-1])]:
            a,b,n=run(w,j,q,ys,prog)
            check(a==b,w,j,q,ys,[i for i in range(len(a)) if a[i]!=b[i]])
            steps+=n
            fixtures+=1
print('PASS instructions',len(prog),'fixtures',fixtures,'steps',steps)
trace=[]
run(4,2,3,[0,1,2],prog,trace)
seen=[]
for i in sorted(set(trace),reverse=True):
    row=prog[i]
    if row[0]!=1: continue
    bad=prog.copy()
    bad[i]=(1,row[1],1-row[2],row[3])
    try: a,b,_=run(4,2,3,[0,1,2],bad)
    except AssertionError: continue
    if a!=b: seen.append(i)
    if len(seen)==5: break
check(len(seen)==5,seen)
print('DETECTED normal exits',seen)
