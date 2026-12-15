"""Register and arithmetic tests. Run after lean --run LaunchCases.lean >listing."""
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
check([len(p) for p in programs.values()]==[25,1215,1215,1221,1221,1227,1227,1233,1233])
steps=cases=hits=0
def packet(a): return frame(a[::-1])
def test(key,a,x,z,j,v):
    global cases,steps,hits
    p=programs[key]
    out,pc,k,stop=interp(p,a,limit=2000000)
    hit=v.startswith("1")
    ref=([v[1:],x]+['']*9) if hit else ([x,'',z,j]+['']*7)
    check(pc==len(p)+hit and stop is None and out==ref,key,a,pc,out,ref)
    cases+=1
    hits+=hit
    steps+=k
for x,j in [('',''),('111010','00')]:
    for b in ['','0','1','011','10011010','0000111101','1'*15]:
        for v in ['', '0','1','01010','11100']:
            test('finish',[x,'',b,j,'',v]+['']*5,x,b,j,v)
        for y in ['','0','1','11111','010101','1011001','1011000','1101100100']:
            for n in (0,1,3,7):
                a=[x,y,b,j]+['']*7
                z=b[n:]
                v=packet(y)+packet(b[:n])
                test("echo"+str(n),a,x,z,j,v)
                test("loop"+str(n),a,x,z,j,'')
print("PASS",cases,"fixtures",hits,"hits",steps,"steps")
seen=[]
prog=programs['echo7']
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
