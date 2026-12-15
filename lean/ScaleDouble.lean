import ScaleProduct
namespace SatReview.Gen.Hist.VM.Scale
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def extend : Listing :=
  [.take 4 4 1 2,.put 4 false 3,.put 4 true 3,.put 4 false 4]
def twiceCode := unitBlock extend 3

theorem doubleBits (q : Nat) (a : Bits) (v : Bool) (h : Forge.binary q = v::a) :
    Forge.binary (2*q) = false::v::a := by
  have t : tidy (Forge.binary q) := cleanDigits (Nat.le_refl _)
  rw [h] at t
  apply tidyUnique (cleanDigits (Nat.le_refl _)) (show tidy (false::v::a) from ⟨t,fun e => by cases e⟩)
  rw [digitsVal (Nat.le_refl (2*q)),Selector.val,← h,binValue]
  exact (Nat.zero_add _).symm

theorem twiceOk (d q : Nat) (r : Bank) :
    Good d twiceCode (Forge.binary q::r) (Forge.binary (2*q)::r) := by
  have a : At extend 0 (.take 4 4 1 2) := rfl
  cases h : Forge.binary q with
  | nil =>
    have z := binValue q
    rw [h,Selector.val] at z
    rw [← z]
    exact ⟨(Route.one (Step.take [[],[],[],[]] [] r a)).weaken (by decide : 1 ≤ 3)⟩
  | cons v xs =>
    rw [doubleBits q xs v h]
    have b : At extend (if v then 2 else 1) (.put 4 v 3) := by cases v <;> rfl
    have c : At extend 3 (.put 4 false 4) := rfl
    have j := Step.take [[],[],[],[]] (v::xs) r a
    have k := Step.put [[],[],[],[]] xs r b
    have l := Step.put [[],[],[],[]] (v::xs) r c
    cases v <;> exact ⟨((Route.one j).join (Route.one k)).join (Route.one l)⟩
#print axioms doubleBits
#print axioms twiceOk
end SatReview.Gen.Hist.VM.Scale
