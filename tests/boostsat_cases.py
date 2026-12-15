from itertools import product
from pathlib import Path
rows=Path('listing').read_text().splitlines()
if len(rows)!=12: raise ValueError('fixture count')
wrong=0
for row,(u,k) in zip(rows,product((2,3,4),range(4))):
    for r,b in zip(row,product('01',repeat=u*k)):
        if int(r)!=('1' in b[::u]): raise ValueError('partition')
        if int(r)!=('1' in b[::max(1,u-1)]): wrong+=1
    if len(row)!=2**(u*k) or row.count('0')*2**k!=len(row): raise ValueError('risk')
if not wrong: raise ValueError('stride mutation undetected')
print('PASS',sum(map(len,rows)),'tapes, exact half-bound,',wrong,'bad strides detected')
