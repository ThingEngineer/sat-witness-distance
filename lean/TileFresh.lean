import TileMachine
namespace SatReview.Gen.Hist.VM.Tile
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem lineLen (x : Aux) (ys : Signals) (i : Nat) :
    (line x ys i).length = ys.length := by
  induction ys generalizing i with
  | nil => rfl
  | cons y _ ih => rw [lineStep,List.length_cons,ih,List.length_cons]
theorem gridLen (xs ys : Signals) (i : Nat) :
    (grid xs ys i).length = xs.length*ys.length := by
  induction xs generalizing i with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons x xs ih =>
    rw [gridStep,lenCat,lineLen,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem fresh {i : Nat} {g : Bits} (xs ys : Signals) (p : i ≤ g.length) :
    (patch xs ys i).next ≤ (written xs ys i g).length := by
  have h := tapeLower (grid xs ys i) g
  rw [gridLen,Nat.add_comm] at h
  rw [(patchSize _ _ _).left]
  exact Nat.le_trans (Nat.add_le_add_right p _) h
theorem continuation (xs ys zs : Signals) (i : Nat) (g u : Bits) (gs : Gates) :
    tape (grid xs ys i ++ gs) g = tape gs (written xs ys i g) ∧
    pending ((patch xs ys i).value ++ zs) u =
      pending zs (pending (patch xs ys i).value u) :=
  ⟨tapeJoin _ _ _,send _ _ _⟩
#print axioms lineLen
#print axioms gridLen
#print axioms fresh
#print axioms continuation
end SatReview.Gen.Hist.VM.Tile
