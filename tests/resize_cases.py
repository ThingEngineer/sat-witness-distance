from itertools import product
from pathlib import Path
def parse(xs):return [tuple(map(int,x.split(','))) for x in xs]
def step(s,op):
    a,d,*r=op
    if a==1:
        s[d]=str(r[0])+s[d]
        return r[1]
    if a!=2:raise ValueError(op)
    i=r[0] if not s[d] else r[1+int(s[d][0])]
    s[d]=s[d][1:]
    return i
count=steps=wrong=0
for idx,row in enumerate(Path('listing').read_text().splitlines()):
    i,k=divmod(idx,3)
    p=parse(row.split()[2:])
    for n in range(8):
        header='1'*n+'0'
        for x in ('','1','010','0001110','11000110'):
            for v in '01':
                guest=header*i+x
                y=(guest,('1' if v=='1' else '')+guest,'')[k]
                target=(y+'0'*n)[:n]
                s=[header+x,'',v+'01101']+['']*19
                pc=0
                for _ in range(20000):
                    if pc==len(p):break
                    pc=step(s,p[pc])
                    steps+=1
                if pc!=len(p) or s[0]!=target:raise ValueError((idx,n,x,v,s,target))
                count+=1
                wrong+=int(target!=y)
if count!=720 or not wrong:raise ValueError(count)
print('PASS',count,'adapter calls,',steps,'steps,',wrong,'raw length mismatches corrected')
