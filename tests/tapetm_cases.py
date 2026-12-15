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
def reference(p,x,b):
    i=0
    s=[x,'']
    for v in b:
        if i>=len(p):return ('0','')
        op=p[i]
        if op[0]==0:return (str(op[1]),s[0])
        i=op[1+int(v)] if op[0]==3 else step(s,op)
    return ('0','')
count=wrong=0
for line in Path('listing').read_text().splitlines():
    row=line.split()
    if row[0]=='P':
        p=parse(row[1:])
        continue
    t,x,a,f,y=row
    b=a[1:]
    if len(b)!=2*int(t) or reference(p,x[1:],b[1::2])!=(f,y[1:]):raise ValueError((p,row))
    wrong+=int(reference(p,x[1:],b[::2])!=(f,y[1:]))
    count+=1
if count!=7620 or wrong==0:raise ValueError((count,wrong))
print('PASS',count,'two-tape simulations,',wrong,'incorrect coin projections distinguished')
