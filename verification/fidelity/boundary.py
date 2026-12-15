# Integer/rational oracle vs hand-transcribed definitions. Does not invoke Lean.
from fractions import Fraction as Q
from itertools import product
def lean_beyond(n,d,a,b):
    return 2*d <= n or max(2*d-n,0)**b <= 2**b*n**a
def oracle(n,d,a,b):
    excess = Q(d)-Q(n,2)
    return excess <= 0 or excess**b <= n**a
count = 0
for n in range(130):
    for d in range(n+3):
        for a,b in [(1,3),(2,6),(1,4),(4,9),(49,100)]:
            assert lean_beyond(n,d,a,b) == oracle(n,d,a,b)
            count += 1
assert lean_beyond(8,6,1,3) and not lean_beyond(8,7,1,3)
assert not lean_beyond(81,44,1,4) and lean_beyond(81,43,1,4)
print('rational radius comparisons',count)
count = 0
for t in range(10):
    T=2**t
    for k in range(T+1):
        for a,b in [(1,2),(3,4),(2,3),(11,20),(9,10)]:
            assert (a*T<=b*k) == (not Q(k,T)<Q(a,b))
            count+=1
        for d in [1,2,3,7,2**t]:
            assert (d*(T-k)<=T) == (Q(k,T)>=1-Q(1,d))
print('rational probability comparisons',count)
assert Q(9,16)>=Q(11,20) and Q(9,16)<Q(2,3)
print('nine successful 4-bit tapes out of 16 clear 55% and fall short of 2/3')
