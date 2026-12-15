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
checks=steps=reports=0
i=-1
for line in Path('listing').read_text().splitlines():
    if line.startswith('R '):
        _,l,n,y=line.split()
        if y!=('b' if int(l)==0 and int(n)>0 else 'b1'+'1'*int(n)):raise ValueError(line)
        reports+=1
        continue
    i+=1
    p=parse(line.split()[2:])
    for n in range(5):
        for a in product('01',repeat=n):
            x=''.join(a)
            for bits in product('01',repeat=3):
                b=''.join(bits)
                s=[x,'',b,'']+['']*18
                pc=0
                for _ in range(10000):
                    if pc==len(p):break
                    pc=step(s,p[pc])
                    steps+=1
                expected=('1' if i!=1 and b[0]=='1' else '')+x
                if pc!=len(p) or s[0]!=expected:raise ValueError((i,x,b,s,expected))
                checks+=1
if reports!=28 or checks!=744:raise ValueError((reports,checks))
print('PASS',checks,'patch calls,',steps,'steps,',reports,'direct report cases')
