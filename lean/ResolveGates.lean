import ResolveAnd
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def gates (x y t c : Wire) (i : Nat) : Gates :=
  [.logic or2 x y i,.logic or2 (plain i) t (i+1),.logic and2 c (plain (i+1)) (i+2)]
def write3 := startOr ;; FirstCopy ;; lastOr ;; NextCopy ;; combine

theorem writeOk {d : Nat} (i : Nat) (g s : Bits) (z : Wire) (xs : Bus)
    (x y t c : Wire) (r : Bank) (hx : short d x) (hy : short d y) (ht : short d t)
    (hc : Trial.Fits d c) (hi : K (i+3) ≤ d) :
    Good d write3 (loaded g (valKey i) (digitsOf c) z xs s x y t r)
      (readIn (tape (gates x y t c i) g) (valKey (i+3)) (valKey (i+2)) z xs s r) := by
  let w := Splice.buf xs
  let a := pushGate (.logic or2 x y i) g
  let b := pushGate (.logic or2 (plain i) t (i+1)) a
  have j := Start.earlier hi
  have k := Start.earlier j
  have l := keyShort (Start.earlier k)
  have u := startOrOk i g (digitsOf c) (digitsOf z) w (wrap t) s x y r
    (Nat.le_of_succ_le hx) (Nat.le_of_succ_le hy) l
  have v := FirstCopyOk i a (digitsOf c) (digitsOf z) w (wrap t) s (digitsOf x) (digitsOf y) r
    k (Nat.le_of_succ_le hx) (Nat.le_of_succ_le hy)
  have q := lastOrOk i a (digitsOf c) (digitsOf z) w s t r l (Nat.le_of_succ_le ht) (keyShort k)
  have m := NextCopyOk (i+1) b (digitsOf c) (digitsOf z) w (digitsOf t) s (valKey i) r j l
    (Nat.le_of_succ_le ht)
  have e := AndOk (i+1) b (digitsOf z) w s c r hi hc.right
  rw [Trial.raise hc] at e
  exact u.next (v.next (q.next (m.next e)))
#print axioms writeOk
end SatReview.Gen.Hist.VM.Resolve
