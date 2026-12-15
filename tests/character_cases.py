"""Register and arithmetic tests. Run after lean --run CharacterCases.lean >listing."""
from pathlib import Path
from ast import parse, FunctionDef, Module
# Reuse only the earlier interpreter, field codec and gate decoder.
root = Path(__file__).resolve().parent
src = parse((root/'start_cases.py').read_text())
exec(compile(Module([f for f in src.body if isinstance(f,FunctionDef) and
    f.name in {'ops','check','binary','frame','interp','key','decode','code','record'}],[]),
    'start_cases.py','exec'))
prog=ops(Path('listing').read_text().split()[2:])
check(len(prog)==93,'listing size')
def marks(n):
    return '1'*n+'0'
def word(k,x):
    return ''.join(str((x>>j)&1) for j in range(k))
def run(k,rs,P,trace=None):
    a=['']*13+['1011','0']
    a[7]=marks(k)
    a[10]=''.join('1'+frame(word(k,j)) for j in rs)+'0'
    a[12]=marks(1<<k)
    res,pc,n,stop=interp(P,a,trace=trace,limit=20000000)
    check(pc==len(P) and stop is None,'exit')
    def cell(t):
        row=''.join(str(1-((j&t).bit_count()%2)) for j in reversed(rs))
        return '1'+frame(word(k,t)[::-1])+frame(row[::-1])
    a[7]=a[12]=''
    a[11]=''.join(cell(t) for t in range(1<<k))+'0'
    return res,a,n
fixtures=steps=0
for k in range(10):
    for rs in [[],[0],[1],[0,1,2,3],[3,3,1,0],[2**100+5,2**k-1,2**k],list(range(11))]:
        a,b,n=run(k,rs,prog)
        check(a==b,k,rs,[j for j in range(len(a)) if a[j]!=b[j]])
        fixtures+=1
        steps+=n
print('PASS instructions',len(prog),'fixtures',fixtures,'steps',steps)
trace=[]
case=(3,[2,1,3])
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
