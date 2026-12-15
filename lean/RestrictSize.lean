import RestrictStage
namespace SatReview.Gen.Hist.VM.Restrict
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem carry {x y : Bits} {r s : Bank} {c : Nat} (l : x.length ≤ y.length)
    (h : (VM.pack r).length ≤ (VM.pack s).length+c) :
    (VM.pack (x::r)).length ≤ (VM.pack (y::s)).length+c := by
  rw [VM.pack,VM.pack,frameLength,frameLength,Nat.add_assoc _ _ c]
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 l)) h

theorem extra {x y : Bits} {r s : Bank} {a c : Nat} (l : x.length ≤ y.length+a)
    (h : (VM.pack r).length ≤ (VM.pack s).length+c) :
    (VM.pack (x::r)).length ≤ (VM.pack (y::s)).length+(2*a+c) := by
  have t := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 l) 1) h
  rw [Nat.mul_add,Nat.add_right_comm _ (2*a) 1,← Nat.add_assoc _ (VM.pack s).length c,
    Nat.add_right_comm _ (2*a) (VM.pack s).length,Nat.add_assoc _ (2*a)] at t
  rw [VM.pack,VM.pack,frameLength,frameLength]
  exact t

def gain (n : Nat) := 2*1+(2*(n+5)+0)

theorem increase (n j : Nat) (h : j < n) (a s : Bits) (k u : Nat) (b z : Bits)
    (v : Bool) (r : Bank) :
    Flow.mass (stateBank n j (v::a) (SelfReduce.unit j v s) k u z r) ≤
      Flow.mass (stateBank n j a s k u (b++z) r) + gain n := by
  have g := SelfReduce.growth n j h v s
  rw [unarySize,unarySize n s,Nat.add_assoc (n+1)] at g
  have e := Hist.plusCancel g
  have l : z.length ≤ (b++z).length := by rw [lenCat]; exact Nat.le_add_left _ _
  unfold Flow.mass stateBank PrepareInput arena
  repeat apply carry (Nat.le_refl _)
  apply carry l
  repeat apply carry (Nat.le_refl _)
  exact extra (Nat.le_refl (a.length+1)) (extra e (Nat.le_refl _))
#print axioms carry
#print axioms extra
#print axioms increase
end SatReview.Gen.Hist.VM.Restrict
