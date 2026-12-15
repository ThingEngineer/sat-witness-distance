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
def cells(x):return ''.join('0' if v=='_' else '1'+v for v in x)
count=steps=0
for i,line in enumerate(Path('listing').read_text().splitlines()):
    p=parse(line.split()[2:])
    for x,y,b in product(('','_','0','1','_0','01','1_'),('','_','0','1','_1','10'),('','0','01','100','110','111','1111')):
        d=i//7
        s=[b,'1011','110','1011','110','011']
        j=1+2*d
        s[j:j+2]=[cells(x),cells(y)]
        target=s[:]
        pc=0
        for _ in range(9*len(b)+1):
            if pc>=132:break
            pc=step(s,p[pc])
            steps+=1
        end=132
        if b:
            m='_01'.index((x or '_')[0])
            a=(i+m)%7
            if a==0:x,y=(y or '_')[0]+x,y[1:]
            elif a<4:x='_01'[a-1]+x[1:]
            else:x,y=x[1:],'_01'[a-4]+y
            target[j:j+2]=[cells(x),cells(y)]
            target[0]=b[1:]
            if len(b)>1:
                target[0]=b[2:]
                if m<2:end=133+m
                elif b[1]=='1' and len(b)>2:
                    target[0]=b[3:]
                    end=134
        if s!=target or end!=pc:raise ValueError((i,x,y,b,pc,end,s,target))
        count+=1
if count!=4116:raise ValueError(count)
print('PASS',count,'interpreter runs,',steps,'steps, all cell types and both sides')
