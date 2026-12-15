import TensorMachine
namespace SatReview.Gen.Hist.VM.Tensor
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem fresh {i : Nat} {g : Bits} (xs ys : Signals) (h : i ≤ g.length) :
    (patch xs ys i).next ≤ (written xs ys i g).length :=
  Cross.keepKeys (pairsM timesM xs ys) (pairsLog timesLog xs ys) h
theorem rowPos (x : Aux) (ys : Signals) (i : Nat) : signed (arm x ys i).value := by
  induction ys generalizing i with
  | nil => intro z h; cases h
  | cons y ys ih =>
    have e : (arm x (y::ys) i).value = aux (i+3)::(arm x ys (i+4)).value := rfl
    rw [e]
    intro z h
    cases h with
    | head => rfl
    | tail _ h => exact ih (i+4) _ h
theorem concat {xs ys : Signals} (a : signed xs) (b : signed ys) : signed (xs++ys) := by
  induction xs with
  | nil => exact b
  | cons x xs ih =>
    rw [List.cons_append]
    intro z h
    cases h with
    | head => exact a _ (.head _)
    | tail _ h => exact ih (fun v hv => a v (.tail _ hv)) z h
theorem positive (xs ys : Signals) (i : Nat) : signed (patch xs ys i).value := by
  induction xs generalizing i with
  | nil => intro z h; cases h
  | cons x xs ih => exact concat (rowPos x ys i) (ih (arm x ys i).next)
#print axioms fresh
#print axioms rowPos
#print axioms concat
#print axioms positive
end SatReview.Gen.Hist.VM.Tensor
