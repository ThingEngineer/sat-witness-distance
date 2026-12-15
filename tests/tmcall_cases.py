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
def words(n):
    for k in range(n+1):
        for x in product('01',repeat=k):yield ''.join(x)
def target(i,x,b):
    if not b or i==0:return 0,''
    if i in (1,2):return int(i==1),x
    if i==3:return (1,x) if len(b)>1 and b[0]=='0' else (0,'')
    if i==4:
        if x.startswith('1'):return (0,'0'+x[1:]) if len(b)>1 else (0,'')
        if not x:return (1,'') if len(b)>=3 else (0,'')
        if len(b)<3:return 0,''
        if b[1]=='0':return 0,x[1:]
        return (1,x[1:]) if len(b)>=4 else (0,'')
    if b[0]=='1':return (1,x) if len(b)>=2 else (0,'')
    return (1,'1'+x) if len(b)>=4 else (0,'')
ps=[]
bounds={}
for row in Path('listing').read_text().splitlines():
    a,*r=row.split()
    if a=='L':ps.append(parse(r[1:]))
    else:bounds[int(r[0]),int(r[1])]=list(map(int,r[2:]))
checks=0
for i,p in enumerate(ps):
    for x in words(4):
        for b in words(6):
            accept,y=target(i//2,x,b)
            s=[x,'',b,'','','']
            pc=0
            for _ in range(bounds[len(x),len(b)][i%2]):
                if pc==len(p) or p[pc][0]==0:break
                pc=step(s,p[pc])
            if not (pc<len(p) and p[pc]==(0,accept) if i%2 else pc==len(p) and s[0]==y):
                raise ValueError((i,x,b,s,pc,accept,y))
            checks+=1
if checks!=47244:raise ValueError(checks)
print('PASS',checks,'raw output and decision cases, including faults and both tape heads')
