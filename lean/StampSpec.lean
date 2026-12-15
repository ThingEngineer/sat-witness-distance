import StampPair
namespace SatReview.Gen.Hist.VM.Stamp
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def item (a : Aux) (w : Bits) (j : Nat × Aux) :=
  let l := signedBit j.snd (w.getD j.fst false)
  seqB (emitA (inv a) (inv root) l) fun _ => emitA a root (inv l)
def itemLog (a : Aux) (w : Bits) (j : Nat × Aux) : Logged (item a w j) :=
  seqLog (emitLog _ _ _) (fun _ => emitLog _ _ _)
def seqRows (a : Aux) (w : Bits) (xs : Signals) (k i : Nat) :=
  (eachLog (itemLog a w) (List.enumFrom k xs) i).gates
theorem split (a x : Aux) (w : Bits) (xs : Signals) (k i : Nat) :
    seqRows a w (x::xs) k i =
      gates a x (w.getD k false) ++ seqRows a w xs (k+1) i :=
  congrArg (fun gs => gates a x (w.getD k false) ++ gs) (Tile.emptyRight (seqRows a w xs (k+1) i))
theorem actual (a : Aux) (w : Bits) (xs : Signals) (i : Nat) :
    (writeLog xs a w i).gates = seqRows a w xs 0 i := Tile.emptyRight _
theorem sameNext (a : Aux) (w : Bits) (xs : Signals) (i : Nat) :
    (writeRow xs a w i).next = i := by
  have t (k : Nat) : (eachA (item a w) (List.enumFrom k xs) i).next = i := by
    induction xs generalizing k with
    | nil => rfl
    | cons _ _ ih => exact ih (k+1)
  exact t 0
theorem splitWord (w : Bits) (k : Nat) (b : Bool) (s : Bits) (h : w.drop k = b::s) :
    w.getD k false = b ∧ w.drop (k+1) = s := by
  induction w generalizing k with
  | nil => cases k <;> cases h
  | cons x w ih =>
    cases k with
    | zero => cases h; exact ⟨rfl,rfl⟩
    | succ k => exact ih k h
#print axioms split
#print axioms actual
#print axioms sameNext
#print axioms splitWord
end SatReview.Gen.Hist.VM.Stamp
