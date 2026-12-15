import AddressingFetch
namespace SatReview.Gen.Hist.VM.Addressing
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def bucket (g i v : Bits) (xs : Signals) (k : Nat) (r : Bank) :=
  Columns.stack g i v (outputBits xs []) (Roster.ticks k::r)
theorem remaining {x : Aux} {xs : Signals} {d : Nat} (l : (outputBits (x::xs) []).length ≤ d) :
    (outKey x).length ≤ d ∧ (outputBits xs []).length ≤ d :=
  Matrix.divide (outKey x) (outputBits xs []) (Nat.le_of_succ_le l)
theorem cut {d : Nat} (xs : Signals) (k : Nat) (g i v : Bits) (r : Bank)
    (h : k ≤ xs.length) (l : (outputBits xs []).length ≤ d) :
    Forge.Walk d 5 Fetch k (bucket g i v xs k r)
      (bucket g i (pending (xs.take k) v) (xs.drop k) 0 r) := by
  induction k generalizing xs v with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      have a := remaining (x:=x) (xs:=xs) l
      let u := outputBits xs []
      let s := Roster.ticks k
      have b := once [g,i,v,[],token (outKey x) u] s r (FetchOk g i v (outKey x) u (s::r) a.left)
      have t := b.append (ih xs (token (outKey x) v) (Nat.le_of_succ_le_succ h) a.right)
      rw [Nat.add_comm 1] at t
      exact t
theorem bounds {d : Nat} (xs : Signals) (k : Nat) (h : k ≤ xs.length)
    (l : (outputBits xs []).length ≤ d) :
    Small (xs.take k) d ∧ (xs.take k).length = k ∧ (outputBits (xs.drop k) []).length ≤ d := by
  induction k generalizing xs with
  | zero =>
    refine ⟨?_,rfl,l⟩
    intro y hy
    cases hy
  | succ k ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      have a := remaining (x:=x) (xs:=xs) l
      have b := ih xs (Nat.le_of_succ_le_succ h) a.right
      refine ⟨?_,congrArg Nat.succ b.right.left,b.right.right⟩
      intro y hy
      have e : y ∈ x::xs.take k := hy
      cases e with
      | head => exact a.left
      | tail _ t => exact b.left _ t
#print axioms remaining
#print axioms cut
#print axioms bounds
end SatReview.Gen.Hist.VM.Addressing
