"""Register and arithmetic tests. Run after lean --run CircuitCases.lean >listing."""
from pathlib import Path
from ast import parse, FunctionDef, Module
# Reuse only the earlier interpreter, field codec and gate decoder.
root = Path(__file__).resolve().parent
src = parse((root/'start_cases.py').read_text())
exec(compile(Module([f for f in src.body if isinstance(f,FunctionDef) and
    f.name in {'ops','check','binary','frame','interp','key','decode','code','record'}],[]),
    'start_cases.py','exec'))
prog=ops(Path('listing').read_text().split()[2:])
from itertools import product
from itertools import product
from random import Random
rng=Random(69)
check(len(prog)==3326,'listing')
def build(rank,ops):
    root=rank[0]
    digits=rank[1:]
    records=[(0,root)]
    values={0:root}
    stream=''
    for mode,keys,signs in ops:
        x,y,z,t=keys
        if mode=='10':
            keys=[0,3,z,0]
            signs='1111'
        if mode=='0':
            keys=[x,y,z,0]
            signs=signs[:3]+'1'
        stream+='1'+''.join(frame(binary(k)) for k in keys)+signs+mode
        bits=[values.get(k,'0')==v for k,v in zip(keys,signs)]
        if mode=='10':
            target=z
            result=int((digits or '0')[0]==values[0])
            digits=digits[1:]
        elif mode=='11':
            target=t
            result=int(sum(bits[:3])>=2)
        else:
            if bits[0] or bits[1]: continue
            target=z
            result=int(signs[2])
        records.insert(0,(target,str(result)))
        values[target]=str(result)
    es=''.join('1'+frame(binary(k))+v for k,v in records)+'0'
    a=['']*11+[stream+'0',rank,'','','','','010','101']
    b=a.copy()
    b[10:13]=[es,'',digits]
    b[16]=str(1-int(root))
    return a,b
def run(case,P,trace=None):
    a,b=case
    out,pc,steps,halt=interp(P,a,trace=trace,limit=400000)
    check(pc==len(P) and halt is None,'exit')
    return out,b,steps
steps=cases=0
for i in range(128):
    rank=''.join(rng.choice('01') for _ in range(i%6+1))
    ops=[(rng.choice(['0','10','11']),[rng.choice([0,2,4,6,256]) for _ in range(4)],
          ''.join(rng.choice('01') for _ in range(4))) for _ in range(i%13)]
    a,b,k=run(build(rank,ops),prog)
    check(a==b,rank,ops,a,b)
    steps+=k
    cases+=1
for root in '01':
    for bit in '01':
        for mode in ['0','10','11']:
            for s in range(8):
                case=build(root+bit,[('10',[0,0,2,0],'1111'),(mode,[0,2,4,6],format(s,'03b')+'1')])
                a,b,k=run(case,prog)
                check(a==b,root,bit,s,mode,a,b)
                steps+=k
                cases+=1
print('PASS instructions',len(prog),'fixtures',cases,'steps',steps)
trace=[]
run(case,prog,trace)
seen=[]
for i in sorted(set(trace)):
    row=prog[i]
    if row[0]!=1: continue
    bad=prog.copy()
    bad[i]=(1,row[1],1-row[2],row[3])
    try: a,b,_=run(case,bad)
    except AssertionError: continue
    if a!=b: seen.append(i)
    if len(seen)==5: break
check(len(seen)==5,seen)
print('DETECTED normal exits',seen)
