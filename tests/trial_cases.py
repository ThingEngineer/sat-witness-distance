"""Register and arithmetic tests. Run after lean --run TrialCases.lean >listing."""
from pathlib import Path
from itertools import product
from ast import parse, FunctionDef, Module
# Reuse only the earlier interpreter, field codec and gate decoder.
root = Path(__file__).resolve().parent
src = parse((root/'start_cases.py').read_text())
exec(compile(Module([f for f in src.body if isinstance(f,FunctionDef) and
    f.name in {'ops','check','binary','frame','interp','key','decode','code','record'}],[]),
    'start_cases.py','exec'))
prog=ops(Path('listing').read_text().split()[2:])
check(len(prog)==705,'listing size')
def digits(i):
    return binary(key(i))[::-1]
def stream(ids):
    return ''.join(frame(binary(key(i))) for i in ids)
def marks(n):
    return '1'*n+'0'
def run(w,b,prog,trace=None):
    # e=w. Input wire w is incoming. Remainder ids are 0 (anchor) through w-1.
    # For w=1 the dropped high bit is the anchor.
    start=w+3
    new=start+8*w
    sent='00101'
    q=stream([w+2])
    tail=stream([w,w+1])
    blank=['']*22+['1001','011']
    def common(i):
        s=blank.copy()
        s[4]=sent
        s[5]=digits(i)
        s[8]=digits(w+1)
        s[9]=digits(w+2)
        s[20]=q
        s[21]=tail
        return s
    a=common(start)
    a[14]=binary(b)[::-1]
    a[15]=stream(reversed(range(w)))
    a[18]=marks(w-1)+marks(w)
    a[19]=marks(w)*2
    a[21]=stream([w])+tail
    result,pc,count,stop=interp(prog,a,trace=trace,limit=2000000)
    check(pc==len(prog) and stop is None,'exit')
    expected=common(new)
    carry=start+5*w-1
    outputs=list(range(carry+3,new,3))
    expected[15]=stream(outputs[::-1])
    expected[20]=stream([carry])+q
    check(result[4].endswith(sent),'suffix')
    gs=decode(result[4][:-len(sent)])
    expected[4]=result[4]
    check(result==expected,'registers',w,b,[j for j in range(len(a)) if result[j]!=expected[j]])
    check(len(gs)==8*w,'gates')
    return gs,count,carry,outputs

def execute(w,b):
    gs,count,c,outs=run(w,b,prog)
    trials=0
    for rem,bit in product(range(1<<w) if w<=6 else [0,1,(1<<w)-1],range(2)):
        env=[rem>>j&1 for j in range(w)]+[bit,0,1]
        for kind,(x,p),(y,q),z,table in gs:
            check(kind==4 and z==(len(env),1),'gate',z)
            env.append(table[2*(env[x]==p)+(env[y]==q)])
        value=sum(env[x]<<j for j,x in enumerate(outs))
        u=(2*rem+bit)%(1<<w)
        t=b%(1<<w)
        check((env[c],value)==(int(u>=t),u-t if u>=t else u),'subtraction',w,b,rem,bit)
        if rem<b and 2*b<=1<<w:
            check((env[c],value)==divmod(2*rem+bit,b),'division')
        trials+=1
    return trials,count
cases=[(w,b) for w in range(1,7) for b in range((1<<w)+2)]
cases.extend([(9,257),(16,32768),(33,2**40+13)])
results=[execute(*c) for c in cases]
print('PASS',len(cases),'listings executed,',sum(x for x,y in results),'arithmetic tests,',sum(y for x,y in results),'instructions')
trace=[]
ref=run(4,5,prog,trace)[0]
detected=[]
for pc in sorted(set(trace)):
    row=prog[pc]
    if row[:2]!=(1,4):
        continue
    broken=prog.copy()
    broken[pc]=(1,4,1-row[2],row[3])
    try:
        bad=run(4,5,broken)[0]
    except (AssertionError,IndexError):
        continue
    if bad!=ref:
        detected.append(pc)
    if len(detected)==5:
        break
check(len(detected)==5,'negative controls')
print('DETECTED five changes with normal exit and different decoded records',detected)

