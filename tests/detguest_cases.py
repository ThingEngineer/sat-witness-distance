"""Register and arithmetic tests. Run after lean --run DetGuestCases.lean >listing."""
from pathlib import Path
from ast import parse, FunctionDef, Module
# Reuse only the earlier interpreter, field codec and gate decoder.
root = Path(__file__).resolve().parent
src = parse((root/'start_cases.py').read_text())
exec(compile(Module([f for f in src.body if isinstance(f,FunctionDef) and
    f.name in {'ops','check','binary','frame','interp','key','decode','code','record'}],[]),
    'start_cases.py','exec'))
lines=Path('listing').read_text().splitlines()
programs={l.split()[1]:ops(l.split()[2:]) for l in lines}
steps=cases=0
for x in ['','0','1','10','01','000000','00101101','1'*66]+[bin(n)[2:] for n in range(32,64)]:
    for key,prog in programs.items():
        a=[x]+['']*8
        ref=[x,x]+['']*7
        if key=='loop': ref[0]=''
        if key=='enter': ref=['']*5+[x]+['']*3
        if key=='leave':
            a=['']*4+[x]+['']*4
            ref=[x]+['']*8
        out,pc,k,stop=interp(prog,a)
        check(out==ref and pc==len(prog)+11*(key in ('loop','echo')) and stop is None,key,x,out,pc)
        steps+=k
        cases+=1
print('PASS',cases,'fixtures',steps,'steps')
a=['0010110']+['']*8
seen=[]
prog=programs['echo']
trace=[]
ref=interp(prog,a,trace=trace)
for i in sorted(set(trace),reverse=True):
    row=prog[i]
    if row[0]!=1: continue
    bad=prog.copy()
    bad[i]=(1,row[1],1-row[2],row[3])
    try: out,pc,k,stop=interp(bad,a,limit=300000)
    except AssertionError: continue
    if pc==ref[1] and stop is None and out!=ref[0]: seen.append(i)
    if len(seen)>=5: break
check(len(seen)==5,seen)
print('DETECTED normal exits',seen)

