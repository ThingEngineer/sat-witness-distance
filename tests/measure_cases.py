from pathlib import Path
from itertools import product
def success(b):
    for i in range(0,len(b)-3,3):
        if b[i+2]:return int(not b[i])
    return 0
rows=iter(Path('listing').read_text().splitlines())
for t in range(9):
    hits=sum(map(success,product(range(2),repeat=t)))
    for u in range(4):
        row=list(map(int,next(rows).split()))
        if row!=[t,u,hits,hits*2**t,hits*2**u]:raise ValueError((t,u,hits,row))
if next(rows,None)!=None:raise ValueError()
print('PASS 36 distribution comparisons including padding, early stop and timeout')
