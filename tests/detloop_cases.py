"""Register and arithmetic tests. Run after lean --run DetLoopCases.lean >listing."""
from pathlib import Path
from ast import parse, FunctionDef, Module
# Reuse only the earlier interpreter, field codec and gate decoder.
root = Path(__file__).resolve().parent
src = parse((root/'start_cases.py').read_text())
exec(compile(Module([f for f in src.body if isinstance(f,FunctionDef) and
    f.name in {'ops','check','binary','frame','interp','key','decode','code','record'}],[]),
    'start_cases.py','exec'))
prog=ops(Path('listing').read_text().split()[2:])
check(len(prog)==49)
def marks(n): return '1'*n+'0'
def num(n): return frame(binary(n))
def nums(xs): return ''.join('1'+num(i) for i in xs)+'0'
def maps(ms): return ''.join('1'+num(q)+nums(xs) for q,xs in ms)+'0'
tail=['001','11']
def test(w,n,k,ms,P,trace=None):
    a=['']*45+['010',marks(w),'110','0101','01001','01','0','111','00','110',marks(k)]+tail
    a[5],a[6]='00100',num(n)+maps(ms)
    b=a.copy()
    if n>=2<<w and k:
        b[5],b[6]='1'+a[5],'00'
    b[55]=''
    out,pc,t,stop=interp(P,a,trace=trace,limit=1000000)
    check(pc==len(P) and stop is None,'exit')
    return out,b,t
cases=steps=0
for w in [0,1,3,7,8,31,32,63,128]:
    for n in [0,(2<<w)-1,2<<w,(2<<w)+1]:
        for k in [0,1,2,5,15]:
            for ms in [[],[(7,[0,1,2]),(3,[0])]]:
                a,b,t=test(w,n,k,ms,prog)
                check(a==b,w,n,k)
                steps+=t
                cases+=1
print('PASS',cases,'counted loops with sentinel active body',steps,'steps')
P=prog
trace=[]
test(7,256,3,[],P,trace)
seen=[]
for i in sorted(set(trace)):
    row=P[i]
    if row[0]!=1: continue
    bad=P.copy()
    bad[i]=(1,row[1],1-row[2],row[3])
    try: a,b,_=test(7,256,3,[],bad)
    except AssertionError: continue
    if a!=b: seen.append(i)
    if len(seen)==3: break
check(len(seen)==3,seen)
print('DETECTED normal exits',seen)
