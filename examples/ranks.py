"""A toy deletion step. This illustrates indexing only."""
K,T=11,4
keep=[0,2]
q,t=divmod(K,T)
b=len(keep)
ranks=[T*(i//b)+keep[i%b] if i<q*b else q*T+i-q*b for i in range(q*b+t)]
assert ranks==[0,2,4,6,8,9,10]
print(ranks)
