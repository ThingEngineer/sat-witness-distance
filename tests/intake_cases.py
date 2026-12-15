from itertools import product
from collections import deque
from pathlib import Path
def parse(xs):return [tuple(map(int,x.split(','))) for x in xs]
def step(s,op):
    a,d,*r=op
    if a==1:
        s[d].appendleft(str(r[0]))
        return r[1]
    if a!=2:raise ValueError(op)
    i=r[0] if not s[d] else r[1+int(s[d][0])]
    if s[d]:s[d].popleft()
    return i
def un(n):return '1'*n+'0'
steps=count=0
for i,row in enumerate(Path('listing').read_text().splitlines()):
    p=parse(row.split()[2:])
    for n in range(5 if i!=2 else 3):
        for body in (['0','100'] if not n else ['0','110100','110000']):
            x=un(n)+body
            L=len(x)
            k=2*L+2
            u=(2,0,L+L*(L+5)+1)[i]
            for a in (product('01',repeat=n) if i==0 else ['0'*n]):
                ans=''.join(a) if i==0 else str(i-1)*n
                b=''.join(('01'*(k-1)+v+'1') for v in reversed(a)) if i==0 else '0'*(k*u*n)
                s=[x,'',b+'101','']+['']*18
                s=list(map(deque,s))
                pc=0
                for _ in range(15000000):
                    if pc==len(p):break
                    pc=step(s,p[pc])
                    steps+=1
                s=list(map(''.join,s))
                rest=body
                for j in reversed(range(n)):rest='11'+un(j)+ans[j]+'0'+rest
                if pc!=len(p) or (s[0],s[6],s[8],s[16],s[19],s[20])!=(ans,'101','0'*u,un(n),rest,un(k)):
                    raise ValueError((i,n,L,k,u,pc,ans,[v[:22] for v in s]))
                count+=1
if count!=114:raise ValueError(count)
print('PASS',count,'integrated client runs,',steps,'instructions')
