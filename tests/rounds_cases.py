"""Register and arithmetic tests. Run after lean --run RoundsCases.lean >listing."""
from pathlib import Path
from ast import parse, FunctionDef, Module
# Reuse only the earlier interpreter, field codec and gate decoder.
root = Path(__file__).resolve().parent
src = parse((root/'start_cases.py').read_text())
exec(compile(Module([f for f in src.body if isinstance(f,FunctionDef) and
    f.name in {'ops','check','binary','frame','interp','key','decode','code','record'}],[]),
    'start_cases.py','exec'))
lines=Path('listing').read_text().splitlines()
programs={int(l.split()[1]):ops(l.split()[2:]) for l in lines}
check([len(p) for p in programs.values()]==[1209,1221,1236])
def marks(n): return '1'*n+'0'
def num(n): return frame(binary(n))
def nums(xs): return ''.join('1'+num(i) for i in xs)+'0'
def maps(ms): return ''.join('1'+num(q)+nums(xs) for q,xs in ms)+'0'
tail=['001','11']
def run(case,P,trace=None):
    w,n,t,ms,k0=case
    y=marks(1)+'0'
    z='0110100'
    ctx=['101',y,z,'01','0'*t,'','','11','000','0'*40,'0']
    a=['']*4+ctx+['']*37+[marks(k0)]+tail
    a[20],a[21]=y,num(n)+maps(ms)
    b=a.copy()
    if k0 and n>=2<<w:
        b[4]='1'+a[4]
        b[21]='00'
    b[6]=z[t*k0:]
    b[52]=''
    out,pc,k,stop=interp(P,a,trace=trace,limit=1200000)
    check(pc==len(P) and stop is None,'exit')
    return out,b,k
steps=cases=0
for w,prog in programs.items():
    for n in [0,1,(2<<w)-1,2<<w,(2<<w)+1,1<<95]:
        for t in [0,5,7,8]:
            for ms in [[],[(0,[]),(9,[2])]]:
                for k0 in [0,1,3,5]:
                    case=w,n,t,ms,k0
                    out,ref,k=run(case,prog)
                    check(out==ref,case,[(i,x,y) for i,(x,y) in enumerate(zip(out,ref)) if x!=y])
                    cases+=1
                    steps+=k
print('PASS loop fixtures',cases,'steps',steps)
case=17,22,5,ms,3
trace=[]
run(case,prog,trace)
seen=[]
for i in sorted(set(trace),reverse=True):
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
