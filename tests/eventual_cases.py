from pathlib import Path
from fractions import Fraction
rows=iter(Path('listing').read_text().splitlines())
checks=0
for n in range(7):
    for l in range(6):
        for x in ('','0','1'):
            a,b,s=next(rows).split()
            if (int(a),int(b),s)!=(n,l,'b'+(x if l==0 and n else '1'*n)):raise ValueError((a,b,s))
            checks+=1
if next(rows,None)!=None:raise ValueError()
rates=0
for d in range(2,65):
    for m in range(d//2+1,d+1):
        p=Fraction(m,d)
        q=(p+Fraction(1,2))/2
        if not Fraction(1,2)<q<p:raise ValueError((p,q))
        for t in range(9):
            k=-(-(m*2**t)//d)
            if not Fraction(k,2**t)>=p>q:raise ValueError()
            rates+=1
print('PASS',checks,'cutoff report examples,',rates,'strict rational sandwiches')
