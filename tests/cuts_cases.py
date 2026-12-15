from pathlib import Path
from fractions import Fraction
from decimal import Decimal, localcontext
tests=ties=0
with localcontext() as c:
    c.prec=110
    for row in Path('listing').read_text().splitlines():
        if row.startswith('p '):
            _,n,flags=row.split()
            t=2**int(n)
            bits=[Fraction(k,t)>=Fraction(2,3) for k in range(t+1)]
        else:
            a,b,n,flags=row.split()
            a,b,n=map(int,(a,b,n))
            x=Decimal(n)/2+Decimal(n)**(Decimal(a)/Decimal(b))
            bits=[]
            for d in range(n+3):
                near=abs(Decimal(d)-x)<Decimal('1e-90')
                if near:
                    if Fraction(2*d-n,2)**b!=n**a:raise ValueError((a,b,n,d))
                    ties+=1
                bits.append(near or Decimal(d)<x)
        if flags!=''.join(str(int(v)) for v in bits):raise ValueError(row)
        tests+=len(bits)
if tests!=35620 or ties<4:raise ValueError((tests,ties))
print('PASS',tests,'threshold checks,',ties,'exact radius ties')
