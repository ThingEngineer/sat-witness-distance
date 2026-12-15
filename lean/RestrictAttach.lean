import AttemptRepeat
namespace SatReview.Gen.Hist.VM.Restrict
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem prependAt {i j d : Nat} {F : Bits → Bits → Bank} (h : PairAt i j F)
    (a b t : Bits) (l : a.length ≤ d) :
    Good d (fetch i j) (F (packetWord a b) t) (F b (a++t)) := by
  have u := readLoop h (rev a []) t b
  rw [revTwice,revLen,List.length_nil,Nat.add_zero] at u
  exact ⟨u.grow (Nat.succ_le_succ (Nat.mul_le_mul_left 3 l))⟩

theorem front (j : Nat) (s : Bits) : unary j [] ++ s = unary j s := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (List.cons true) ih
#print axioms prependAt
#print axioms front
end SatReview.Gen.Hist.VM.Restrict
