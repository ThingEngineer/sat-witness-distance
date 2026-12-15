import DividerRoom
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
structure Stable (a : Plan) (d j : Nat) : Prop where
  fresh : (part a j).next = nextID a j
  length : (part a j).value.snd.length = widthD a
  remainder : Trial.Ready d (part a j).value.snd
  quotient : Trial.Ready d (part a j).value.fst
  count : (part a j).value.fst.length = j

theorem stable {a : Plan} {d : Nat} (h : Suitable a d) (j : Nat) (l : j ≤ widthD a) :
    Stable a d j := by
  induction j with
  | zero =>
    have hv : Trial.Ready d (number (consts a.e) (widthD a) 0) := by
      rw [constantZero]
      exact zerosReady h.constants _
    exact ⟨rfl,numberSize _ _ _,hv,emptyReady _,rfl⟩
  | succ j ih =>
    have u := ih (Nat.le_of_succ_le l)
    have hi := h.bound l
    rw [← u.fresh] at hi
    have b := maintained (n:=a.n) (part a j).next a.b (inputD a) j (part a j).value
      u.length h.width h.constants u.remainder (h.atBit l) hi
    have fk : (part a (j+1)).next = (part a j).next + 8*widthD a := b.left
    rw [u.fresh,← nextIdEq] at fk
    exact ⟨fk,b.right.left,b.right.right.left,readyCons b.right.right.right u.quotient,
      congrArg Nat.succ u.count⟩
#print axioms stable
end SatReview.Gen.Hist.VM.Divider
