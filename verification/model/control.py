from itertools import product
from pathlib import Path
from collections import Counter
import os, subprocess

# -1 blank, 0 and 1 occupied. No stack representation in the reference machine.
def sparse(table, x, b):
    sheets=[dict(enumerate(map(int,x))), {}]
    heads=[0,0]
    pc=0
    touched=set()
    for coin in b:
        if pc>=len(table):
            return 0,'','invalid'
        cmd=table[pc]
        if cmd[0]=='h':
            pos=heads[0]; out=''
            while pos in sheets[0]:
                out+=str(sheets[0][pos]); pos+=1
            return cmd[1],out,'halt'
        if cmd[0]=='t':
            pc=cmd[int(coin)+1]
            continue
        i=cmd[1]; p=heads[i]; w=sheets[i]
        v=w.get(p,-1)
        (op,change),pc=cmd[2+v+1]
        coverage.add((i,v,op,change))
        if op=='l':
            heads[i]-=1
        else:
            if change==-1: w.pop(p,None)
            else: w[p]=change
            if op=='r': heads[i]+=1
        if min(heads)<0: negative.add((min(heads),i))
    return 0,'','timeout'

def guest(code,x,b,limit,emit):
    # Execute printed TMCall listings, using stack tops at the END.
    reg=[list(reversed(x)),[],list(reversed(b)),[],[],[]]; pc=0
    for t in range(limit+1):
        if pc==len(code):
            assert emit
            return ''.join(reversed(reg[0])),t
        op,*args=code[pc]
        if op==0:
            assert not emit and t<limit
            return args[0],t+1
        if op==1:
            i,v,pc=args
            reg[i].append(str(v))
        elif op==2:
            i,e,z,o=args
            pc=e if not reg[i] else (z,o)[int(reg[i].pop())]
        else:
            raise AssertionError('unexpected flip after draw')
    raise AssertionError((t,limit,pc))

def H(v): return ('h',v)
def T(a,b): return ('t',a,b)
L=('l',None)
R=lambda v: ('r',v)
S=lambda v: ('s',v)
def A(i,op,j): return ('a',i,*([(op,j)]*3))
def I(i,x,y,z): return ('a',i,x,y,z)

tables=[
 [],[H(0)],[H(1)],[T(1,98),H(1)],
 [A(0,L,1),A(0,L,2),A(0,S(1),3),H(1)],
 [A(0,R(1),1),A(0,S(-1),2),A(0,L,3),H(0)],
 [T(1,4),A(0,R(-1),2),T(3,7),H(0),T(5,3),A(0,L,6),A(0,S(1),7),H(1)],
 [A(1,R(1),1),A(1,L,2),I(1,(S(1),1),(L,1),(S(0),3)),T(4,5),A(0,S(0),6),A(0,S(1),6),H(1)],
 [I(0,(L,1),(R(-1),2),(S(0),3)),T(2,5),A(1,L,3),T(5,4),T(2,6),H(0),H(1)],
 [T(1,4),I(1,(R(0),2),(R(1),5),(S(-1),6)),A(1,L,3),T(1,4),A(0,L,5),A(0,S(1),6),H(0)],
 [A(0,L,1),A(0,R(1),2),I(0,(R(0),5),(S(1),3),(S(0),3)),A(0,L,4),H(1),A(0,L,3)],
 [T(1,2),T(3,4),T(4,1),T(0,5),T(1,6),H(0),H(1)],
]
# Cover each of seven edits on both sides with a nontrivial continuation.
for i in [0,1]:
    for e in [L,S(-1),S(0),S(1),R(-1),R(0),R(1)]:
        tables.append([A(i,R(1),1),A(i,L,2),A(i,e,3),
                      I(i,(L,4),(S(1),5),(R(-1),6)),T(5,6),H(1),H(0)])
boolstr=['false','true']
def lit(inst):
    op,i,*acts=inst
    if op=='h': return '.halt '+boolstr[i]
    if op=='t': return f'.toss {i} {acts[0]}'
    def action(x):
        (op,v),j=x
        edit='.left' if op=='l' else ('.stay ' if op=='s' else '.right ')+('none' if v<0 else '(some '+boolstr[v]+')')
        return '('+edit+','+str(j)+')'
    return '.inspect '+boolstr[i]+' '+' '.join(map(action,acts))
xs=['','0','1','1010','0111','11111','11000']
def lbits(x):return '['+','.join(boolstr[int(i)] for i in x)+']'
generated='def tables : List Table := [\n  '+',\n  '.join('['+','.join(map(lit,c))+']' for c in tables)+']\n'
generated+='def inputs : List Bits := ['+','.join(map(lbits,xs))+']\n'
source='''import StandardTheorems
open SatReview SatReview.Gen.Hist.VM SatReview.Gen.Hist.VM.TapeTM
def one (v : Bool) := if v then 1 else 0
def bits (x : Bits) := String.mk (x.map (fun v => if v then '1' else '0'))
def code : Ins → List Nat
 | .take i e z o => [2,i,e,z,o]
 | .put i v j => [1,i,one v,j]
 | .halt v => [0,one v]
 | .flip z o => [3,z,o]
def printCode (c : Listing) : IO Unit :=
  IO.println (String.intercalate " " (c.map (fun i => String.intercalate "," ((code i).map toString))))
def words : Nat → List Bits
 | 0 => [[]]
 | n+1 => (words n).map (List.cons false) ++ (words n).map (List.cons true)
'''+generated+'''
def main : IO Unit := do
  for c in tables do
    printCode (TMCall.emit c)
    printCode (TMCall.judge c)
    for x in inputs do
      for t in List.range 8 do
        IO.println (toString (TMCall.fullTime x.length t) ++ " " ++ toString (TMCall.fee x.length t + 1))
        let m : Machine := ⟨c,⟨t,0⟩⟩
        for b in words t do
          let r := result m x b
          IO.println (toString (one r.fst) ++ bits r.snd)
'''
Path('Sparse.lean').write_text(source)
r=subprocess.run([os.environ['L'],'--run','Sparse.lean'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
Path('sparse.raw').write_text(r.stdout)
if r.returncode: raise Exception(r.stdout[:3000])
raw=iter(r.stdout.splitlines())
def parse():return [list(map(int,ins.split(','))) for ins in next(raw).split()]
counts=Counter(); peak=[0,0]; coverage=set(); negative=set()
for k,c in enumerate(tables):
    emit,judge=parse(),parse()
    for x in xs:
        for t in range(8):
            full,fee=map(int,next(raw).split())
            for b in map(''.join,product('01',repeat=t)):
                h,out,status=sparse(c,x,b)
                counts[status]+=1
                direct=next(raw)
                assert direct==str(h)+out, (k,x,b,direct,h,out)
                y,r=guest(emit,x,b,full,True)
                z,s=guest(judge,x,b,fee,False)
                assert (h,out)==(z,y),(k,x,b,h,out,z,y)
                peak=max(peak[0],r),max(peak[1],s)
assert next(raw,None) is None
print('PASS',len(tables),'tables',len(xs),'inputs',sum(counts.values()),'runs vs sparse coordinate tapes each for TapeTM.result and TMCall.emit + TMCall.judge listings.')
print(dict(counts),'peak steps (emit, judge)',peak,'distinct edits and symbols',len(coverage),'negative heads',sorted(negative))
