#!/usr/bin/env python3
"""Independent register execution, circuit checks and continuity with checkpoint 31."""
from pathlib import Path
from collections import Counter
import sys
import hashlib

def check(ok,*why):
    if not ok:
        raise AssertionError(why)

def bits(w):
    check(w.startswith('b') and set(w[1:])<=set('01'),w)
    return w[1:]

def ops(seq):
    return [tuple(map(int,x.split(','))) for x in seq]

def values(w):
    return list(map(int,w.split(',')))

def binary(n):
    return bin(n)[2:] if n else ''

def frame(w):
    return ''.join('1'+v for v in w)+'0'

def pack(xs):
    return ''.join(map(frame,xs))

def interp(P,x,pc=0,limit=150000000,trace=None):
    stacks=[bytearray(int(c) for c in reversed(a)) for a in x]
    k=0
    stop=None
    while 0<=pc<len(P):
        k+=1
        if k>limit:
            raise AssertionError(('limit',pc,k))
        if trace is not None:
            trace.append(pc)
        u=P[pc]
        if u[0]==0:
            stop=u[1]
            break
        a=stacks[u[1]]
        if u[0]==1:
            a.append(u[2])
            pc=u[3]
        elif u[0]==2:
            pc=u[3+a.pop()] if a else u[2]
        else:
            raise AssertionError(('opcode',u))
    return [''.join(map(str,reversed(a))) for a in stacks],pc,k,stop

def key(i):
    return 2*i+(i>0)

def token(i):
    return '1'+frame(binary(key(i)))

def code(i,positive=True):
    return (key(i),int(positive))

def record(kind,x,y=(0,1),z=(0,1),truth=''):
    fields=[x,y,z,(0,1)]
    return ('1'+''.join(frame(binary(k)) for k,b in fields)
            +''.join(str(b) for k,b in fields)+'1'*kind+'0'+truth)

def reference(n,v):
    # Allocate the ordinary inputs, followed by the zero and one constants.
    gates=[record(0,code(j)) for j in range(1,n+2)]
    gates.extend([record(1,code(n,False)),record(1,code(n+1))])
    carry=n+1
    i=n+2
    for j in range(n+2):
        x=code(j if j<n else n)
        y=code(n+((v>>j)&1),False)
        c=code(carry)
        for off,(a,b,truth) in enumerate([(x,y,'0110'),(code(i),c,'0110'),(x,y,'1000'),
                          (code(i),c,'1000'),(code(i+2),code(i+3),'1110')]):
            gates.append(record(4,a,b,code(i+off),truth))
        carry=i+4
        i+=5
    gates.append(record(1,code(carry,False)))
    return ''.join(gates[::-1])

def decode(w):
    pos=0
    def take():
        nonlocal pos
        pos+=1
        return int(w[pos-1])
    def wire():
        s=''
        while take():
            s+=str(take())
        k=int('0'+s,2)
        check(binary(k)==s and (k==0 or k>1 and k%2==1),'wire',k)
        return k//2
    gates=[]
    while pos<len(w):
        check(take()==1,'marker')
        ids=[wire() for _ in range(4)]
        fields=[(k,take()) for k in ids]
        check(fields[3]==(0,1),'fourth')
        kind=0
        while take():
            kind+=1
        check(kind in (0,1,4),'kind')
        f=[take() for _ in range(4)][::-1] if kind==4 else None
        gates.append((kind,*fields[:3],f))
    return gates[::-1]

def evaluate(gates,n,j,rows):
    # The anchor is the low bit of the rank. The only other externally
    # assigned values are the two pinned constants.
    env=[(j>>k)&1 for k in range(n)]+[0,1]
    def read(x):
        return int(env[x[0]]==x[1])
    checks=[]
    for kind,x,y,z,f in gates:
        if kind==1:
            checks.append(read(x))
        elif kind==4:
            check(z==(len(env),1),'fresh',z,len(env))
            env.append(f[2*read(x)+read(y)])
    check(len(checks)==3 and checks[:2]==[1,1],'pins')
    valid=all(any(env[i]==s for i,s in row) for row in rows)
    check(valid==bool(checks[2]),'signed rows versus pin value',j)
    return valid

def cnf(w,n):
    check(w.startswith('1'*n+'0'),'variable header')
    pos=n+1
    def unary():
        nonlocal pos
        k=w.index('0',pos)-pos
        pos+=k+1
        return k
    clauses=[]
    while w[pos]=='1':
        pos+=1
        row=[]
        while w[pos]=='1':
            pos+=1
            i=unary()
            check(i<n,'input variable')
            row.append((i,int(w[pos])))
            pos+=1
        pos+=1
        clauses.append(row)
    check(w[pos:]=='0','source end')
    return clauses

def blank(t,s,h,tail):
    return ['']*4+[t]+['']*10+[s,h,'','']+tail

def result(t,s,h,tail,n,w):
    fresh=6*(n+2)
    return (['']*4+[w+t,binary(key(fresh))[::-1],'','',binary(key(n))[::-1],binary(key(n+1))[::-1]]
            +['']*5+[s,h,'',''.join(token(i) for i in reversed(range(n)))+'0']+tail)

tests=[]
examples={}
for line in Path(sys.argv[1]).read_text().splitlines():
    tag,a,*fields=line.split()
    if tag=='L':
        check(a=='start','listing')
        P=ops(fields)
    elif tag=='C':
        check(a=='start' and fields[:2]==['0','122983'] and len(fields[2:])==122983,'physical')
    elif tag=='fees':
        check(values(a)==[1708,339864,2,14784978522049,4],'fees')
    elif tag=='T':
        check(len(fields)==44,'bank')
        tests.append((*values(a),list(map(bits,fields[:22])),list(map(bits,fields[22:]))))
    elif tag=='A':
        examples[a]=tuple(map(bits,fields))
    else:
        raise AssertionError('fixture tag')
check(len(P)==1708 and len(tests)==79 and set(examples)==set('DHWM'),'extent')

# Treat the prefix as an isolated circuit with an empty terminal list.
# Only the harness adds the two delimiters for this cross-check.
prev=Path(sys.argv[2])
check(hashlib.sha256(prev.read_bytes()).hexdigest()=='38cab2354e9a30360276a1507307b4f5a930ef36b452efc473fc1ea447ed856c','previous fixture')
saved={}
for line in prev.read_text().splitlines():
    name,dim,*data=line.split()
    if name in examples:
        saved[name]=bits(data[0])
    elif name=='L' and dim=='emit':
        converter=ops(data)
check(len(converter)==2545,'converter')
def signed_rows(w,n):
    x=['']*4+['0'+w+'0']+['']*13
    a,end,count,stop=interp(converter,x)
    check(stop is None and end==len(converter),'converter halt')
    s,o=a[8],a[15]
    pos=0
    def read_key():
        nonlocal pos
        check(o[pos]=='1','owner start')
        pos+=1
        value=0
        while o[pos]=='1':
            value=value*2+int(o[pos+1])
            pos+=2
        pos+=1
        check(key(value//2)==value,'owner class')
        return value//2
    rows=[]
    for i in range(0,len(s)-1,4):
        check(s[i]=='1','row start')
        indices=[read_key() for _ in range(3)]
        check(indices==[read_key() for _ in range(3)],'row copy')
        rows.append(list(zip(indices,map(int,s[i+1:i+4]))))
    check(s[-1]=='0' and len(rows)==26*n+57 and read_key()==0 and o[pos:]=='0','row shape')
    return rows

freq=Counter()
actual={}
checks=Counter()
seen=set()
for j,(n,v,size,next_id,x,y) in enumerate(tests):
    s,h,t=x[15],x[16],x[4]
    cnf(s,n)
    check(h.startswith(frame(binary(v))),'number frame')
    check(x==blank(t,s,h,['10','','011']),'input layout')
    check(size==6*n+14 and next_id==6*n+12,'counts')
    w=reference(n,v)
    check(result(t,s,h,x[19:],n,w)==y,'reference',n,v)
    a,end,k,stop=interp(P,x)
    check(end==len(P) and stop is None and a==y,'producer',n,v,k)
    check(k<=339864*(len(pack(x))+1)**2,'charge')
    freq['steps']+=k
    actual[n,v,h,s]=a[4]
    gates=decode(a[4][:len(w)])
    check(len(gates)==size,'decoded count')
    rows=signed_rows(a[4][:len(w)],n)
    if v<=2**n:
        if n<=5:
            seen.add((n,v))
        for rank in (range(2**n) if n<=9 else sorted({0,1,v-1,v,(1<<n)-1})):
            if not 0<=rank<2**n:
                continue
            passed=evaluate(gates,n,rank,rows)
            check(passed==(rank<v),'incorrect cut',n,v,rank)
            checks[passed]+=1
    else:
        freq['above range']+=1
check(seen=={(n,v) for n in range(1,6) for v in range(2**n+1)},'coverage')
print('PASS register runs',len(tests),'steps',freq['steps'],'compiler-only limits',freq['above range'])
print('PASS exhaustive small pairs',len(seen),'all rank checks',sum(checks.values()),'accepted',checks[1],'rejected',checks[0])

# Compare with the independently archived full compiler tapes.
check(len(saved)==4,'checkpoint 31 examples')
for name,(rest,prefix,h) in examples.items():
    n,v,s=next((n,v,s) for (n,v,hist,s),t in actual.items() if hist==h and t==prefix)
    check(rest+actual[n,v,h,s]==saved[name],'compiler continuity',name)
    print('PASS tape',name,'prefix',len(prefix),'later fields',len(rest),'full',len(saved[name]))

# Change five live pushes onto the gate tape. A valid counterexample must halt normally, with different data.
n,v,_,_,x,y=tests[5]
trace=[]
interp(P,x,trace=trace)
def fault(pc):
    code=P.copy()
    op,r,b,dest=code[pc]
    code[pc]=(op,r,1-b,dest)
    a,end,k,stop=interp(code,x)
    check(stop is None and end==len(P) and a!=y,'missed live mutation',pc)
    return [i for i in range(len(y)) if a[i]!=y[i]]
pcs=sorted({i for i in trace if P[i][:2]==(1,4)})
fixed=[i for i in pcs if P[i][3]==i+1]
targets=sorted({fixed[i] for i in (0,len(fixed)//4,len(fixed)//2,-2,-1)})
check(len(targets)==5,'fault choices')
for i in targets:
    check(fault(i)==[4],'nonlocal corruption',i)
print('DETECTED five register corruptions with normal exit',targets)

