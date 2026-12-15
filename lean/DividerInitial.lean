import DividerMachine
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem memberRead (xs : Bus) (x z : Wire) (hx : x ∈ xs) :
    ∃ j, xs.getD j z = x := by
  induction xs with
  | nil => cases hx
  | cons _ _ ih =>
    cases hx with
    | head => exact ⟨0,rfl⟩
    | tail _ h =>
      cases ih h with
      | intro j t => exact ⟨j+1,t⟩

def firstPlan (e b : Nat) : Plan := ⟨e,lengthID e,e+2,b,extended e⟩

theorem initial (e b v : Nat) (t : Bits) :
    Framed (firstPlan e b) (tape (initialPart e v) t) := by
  have ready : ∀ x, x ∈ extended e → x.pos = true := by
    intro x hx
    cases memberRead (extended e) x (plain (e+1)) hx with
    | intro j l =>
      have h := congrArg Wire.pos (rankPositive e j).symm
      rw [← l]
      exact h
  have early : e+2 ≤ lengthID e :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_add_right (e+3) (5*(widthOf e)))
  have sizeEq := prefixCount e v
  have s : lengthID e ≤ (initialPart e v).length := by
    rw [sizeEq.left,sizeEq.right.right]
    exact Nat.le_add_right (6*e+18) 2
  exact ⟨extendedSize e,ready,early,Nat.le_trans s
    (Nat.le_trans (Nat.le_add_right _ _) (tapeLower _ _))⟩

theorem firstMachine (e b v : Nat) (t : Bits) (r : Bank) (coins : Bits) :
    let a := firstPlan e b
    let g := tape (initialPart e v) t
    run deviceD (VM.pack (arena (inletD a g r))) coins =
      (true,VM.pack (arena (endD a g r))) :=
  machineExact (initial e b v t) r coins
#print axioms memberRead
#print axioms initial
#print axioms firstMachine
end SatReview.Gen.Hist.VM.Divider
