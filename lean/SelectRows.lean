import SelectDimension
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
theorem cubeIdentity (d : Nat) : Walsh.triples (d+1) = ((d+3)*d+3)*d+1 := by
  have e : (d+1)*(d+1) = (d+2)*d+1 := by
    rw [Nat.mul_succ (d+1) d,Nat.succ_mul (d+1) d,Nat.add_assoc]
  have f : (d+2)*d+1+(d+2) = (d+3)*d+3 := by
    rw [Nat.succ_mul (d+2) d,Nat.add_assoc,Nat.add_comm 1 d.succ.succ]
    rfl
  rw [Walsh.triples,e,Nat.mul_comm (d+1),Nat.mul_succ _ d,← f,
    Rank.addProduct _ (d+2) d,Nat.add_assoc _ ((d+2)*d) 1]

theorem rowVal (N M : Nat) :
    val (rowBits (N+2+M))+1 = Walsh.targetRows (Walsh.dimension N M) := by
  rw [rowBits,valCons,term,hornerVal,hornerVal,dimValue,Walsh.targetRows,cubeIdentity,
    Nat.mul_succ,Nat.add_comm (bit true)]
  rfl

theorem rowClean (n : Nat) : tidy (rowBits n) := by
  have a : tidy [true] := ⟨True.intro,fun _ => rfl⟩
  have b := raisedClean n a 8
  have c := raisedClean n (plusClean b) 8
  exact ⟨raisedClean n (plusClean c) 8,fun _ => rfl⟩

theorem rowWidth (N M : Nat) :
    (rowBits (N+2+M)).length = Walsh.addressWidth (Walsh.dimension N M) :=
  widthExact (rowClean _) (rowVal N M)

def depth (s : Nat) := 2+s*8
def middle (s : Nat) := depth s+1+s*8
def limit (s : Nat) := middle s+1+s*8+1

theorem dimLen (s : Nat) : (dimBits s).length ≤ depth s :=
  raisedSize (a:=[true]) (show 1 ≤ 2 by decide) 8

theorem middleLen (s : Nat) : (horner s (dimBits s)).length ≤ middle s :=
  raisedSize (plusSize (dimLen s) (Nat.le_add_right 2 _)) 8

theorem middleTwo (s : Nat) : 2 ≤ middle s :=
  Nat.le_trans (Nat.le_add_right 2 _) (Nat.le_trans (Nat.le_succ (depth s)) (Nat.le_add_right _ _))

theorem rowLen (s : Nat) : (rowBits s).length ≤ limit s :=
  Nat.succ_le_succ (raisedSize (plusSize (middleLen s) (middleTwo s)) 8)
#print axioms cubeIdentity
#print axioms rowVal
#print axioms rowClean
#print axioms rowWidth
#print axioms dimLen
#print axioms middleLen
#print axioms middleTwo
#print axioms rowLen
end SatReview.Gen.Hist.VM.Selector
