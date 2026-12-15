"""Register and arithmetic tests. Run after lean --run CookCases.lean >listing."""
from pathlib import Path
from ast import parse, FunctionDef, Module
# Reuse only the earlier interpreter, field codec and gate decoder.
root = Path(__file__).resolve().parent
src = parse((root/'start_cases.py').read_text())
exec(compile(Module([f for f in src.body if isinstance(f,FunctionDef) and
    f.name in {'ops','check','binary','frame','interp','key','decode','code','record'}],[]),
    'start_cases.py','exec'))
lines=Path('listing').read_text().splitlines()
def pair(a,b):return (a+b)**2+a
def pc(t,i): return pair(t,pair(i,0))
def cell(t,d,k,v):return pair(t,pair(k,1+3*d+v))
def expected(op,t,x):
    stem='1'*len(x)+'0'+x
    N=len(stem)+t
    L=int(op!=0)
    rows=[]
    def pin(i): rows.append([(i,1)])
    pin(0)
    for k in reversed(range(N+1)):pin(cell(0,1,k,0))
    for k in reversed(range(len(stem))):pin(cell(0,0,k,1+int(stem[k])))
    for k in reversed(range(len(stem),N+1)):pin(cell(0,0,k,0))
    if t:
        for i in reversed(range(L+1)):
            cmd=op if i==0 else 0
            for a in range(3):
                j=1 if cmd==2 or cmd==3 and a!=2 else i
                rows.append([(pc(0,i),0),(cell(0,int(cmd==3),0,a),0),(pc(1,j),1)])
            for d in range(2):
                for k in reversed(range(N)):
                    if cmd==2 and d==0 and k==0:
                        rows.append([(pc(0,i),0),(cell(1,d,k,2),1)])
                        continue
                    j=k-int(cmd==2 and d==0)+int(cmd==3 and d==1)
                    for a in range(3):
                        rows.append([(pc(0,i),0),(cell(0,d,j,a),0),(cell(1,d,k,a),1)])
        for d in range(2):pin(cell(1,d,N,0))
    for i in reversed(range(L+1)):
        if i or op!=1:rows.append([(pc(t,i),0)])
    return ''.join('1'+''.join('1'+'1'*k+'0'+str(v) for k,v in r)+'0' for r in rows)+'0'
check(len(lines)==8)
steps=tests=0
for j,line in enumerate(lines):
    P=ops(line.split()[2:])
    for x in ([''] if j%2 else ['','0','1']):
        a=[x]+['']*10
        ref=a.copy()
        b=expected(j//2,j%2,x)
        ref[0]='1'*(len(b)+1)+'0'+b
        ref[8]='0'*len(b)
        y,pc0,k,h=interp(P,a)
        check(pc0==len(P) and h is None and y==ref,j,x,len(y[0]),len(ref[0]))
        steps+=k
        tests+=1
print('PASS',tests,'complete SAT encodings',steps,'steps')
