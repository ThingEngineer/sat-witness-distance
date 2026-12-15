"""Register and arithmetic tests. Run after lean --run CompleteCases.lean >listing."""
from pathlib import Path
from ast import parse, FunctionDef, Module
# Reuse only the earlier interpreter, field codec and gate decoder.
root = Path(__file__).resolve().parent
src = parse((root/'start_cases.py').read_text())
exec(compile(Module([f for f in src.body if isinstance(f,FunctionDef) and
    f.name in {'ops','check','binary','frame','interp','key','decode','code','record'}],[]),
    'start_cases.py','exec'))
prog=ops(Path('listing').read_text().split()[2:])
check(len(prog)==2279,'listing size')
def digits(i):
    return binary(key(i))[::-1]
def stream(ids):
    return ''.join(frame(binary(key(i))) for i in ids)
def marks(n):
    return '1'*n+'0'
def token(j):
    return '1'+frame(binary(2*j))
def signals(xs):
    return ''.join(map(token,xs))+'0'
def bits(k,n):
    return ''.join(str(n>>j&1) for j in range(k))
def run(k,d,rows,i,c,P,trace=None):
    xs=[(j*3+2)%7 for j in range(2*k*c)]
    z=''.join('1'+frame(bits(k,n)[::-1])+frame(w[::-1]) for n,w in enumerate(rows))+'0'
    g='1'*i+'0'
    pending='0'
    ids=[]
    a=['']*24+['1011','0']
    a[4:17]=[g,binary(2*i)[::-1],'','',signals(xs),'','',marks(k),marks(c),z,marks(d),'101',pending]
    res,pc,steps,stop=interp(P,a,trace=trace,limit=20000000)
    check(pc==len(P) and stop is None,'exit')
    a[12]=''
    for _copy in range(c):
        outputs=[]
        for _ in range(2):
            ys=list(range(i,i+d))
            outputs.append(ys)
            for y in ys:
                g=record(0,(2*y,1))+g
                i+=1
            for n,w in enumerate(rows):
                acc,p=(xs[0],n&1) if k else (0,1)
                for x,b in zip(xs[1:k],bits(k,n)[1:]):
                    g='1'+''.join(frame(binary(2*j)) for j in (acc,x,0,i))+str(p)+b+'01'+'111110'+g
                    acc,p=i,1
                    i+=1
                for y,b in zip(ys,w):
                    for sign in [0,1]:
                        g=record(2,(2*acc,p if sign else 1-p),(0,sign),(2*y,int(b)^sign))+g
            xs=xs[k:]
        for x in outputs[0]:
            for y in outputs[1]:
                g='1'+''.join(frame(binary(2*j)) for j in (x,y,0,i))+'1111111111'+g
                ids.append(i)
                i+=1
    a[4:18]=[signals(ids)+g]+['']*13
    return res,a,steps
fixtures=steps=0
for k in range(4):
    for d in range(4):
        rows=[''.join(str((n*j+j+n)%2) for j in range(d)) for n in range(1<<k)]
        for i,c in [(0,0),(1,1),(15,2),(127,3)]:
            a,b,n=run(k,d,rows,i,c,prog)
            check(a==b,k,d,i,[j for j in range(len(a)) if a[j]!=b[j]])
            fixtures+=1
            steps+=n
print('PASS instructions',len(prog),'fixtures',fixtures,'steps',steps)
trace=[]
case=(1,2,['01','11'],7,2)
run(*case,prog,trace)
seen=[]
for i in sorted(set(trace),reverse=True):
    row=prog[i]
    if row[0]!=1: continue
    bad=prog.copy()
    bad[i]=(1,row[1],1-row[2],row[3])
    try: a,b,_=run(*case,bad)
    except AssertionError: continue
    if a!=b: seen.append(i)
    if len(seen)==5: break
check(len(seen)==5,seen)
print('DETECTED normal exits',seen)
