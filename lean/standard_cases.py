from pathlib import Path
count=wrong=0
for row in Path('listing').read_text().splitlines():
    n,k,d,x,y,z=row.split()
    n=int(n)
    tag='1'*n+'0'
    expected='b'+tag*(int(d)+1)+('100' if int(k) else '0')
    if expected!=x or z!='b'+(y[1:]+'0'*n)[:n]:raise ValueError(row)
    wrong+=int(x!='b'+tag*(2-int(d))+('100' if int(k) else '0'))
    count+=1
if count!=384 or wrong!=count:raise ValueError((count,wrong))
print('PASS',count,'formula and pair encodings including zero width and empty clause')
