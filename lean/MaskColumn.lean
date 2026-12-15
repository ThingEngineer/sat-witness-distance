import MaskCapture
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def columnCode := transform ;; treeCode false ;; collect

def columnTrace (r : Nat) (xs : Signals) (f : Nat → Nat) (j : Nat) :
    Logged (column r xs f j) := treeLog r false (maskAt xs f j 0)

theorem columnOk {d j i r : Nat} (xs : Signals) (ys : List Nat) (f : Nat → Nat)
    (p : Every positive xs) (q : small d xs) (h : supplies d ys f 0 xs.length)
    (hj : j+1 ≤ d) (len : xs.length ≤ d) (l : xs.length = 2^r) (hr : r ≤ d)
    (keyRoom : K (i+2^r) ≤ d) (g t v : Bits) (rest : Bank) :
    let a := column r xs f j i
    Good d columnCode (input g i xs (markers r [false]) t j ys (v::rest))
      (restAt (tape (columnTrace r xs f j i).gates g) a.next t (j+1)
        (signal a.value v) rest) := by
  let z := maskAt xs f j 0
  let a := tree r false z i
  have b := maskSafe xs f j 0 q
  have sizeEq : z.length = 2^r := b.right.trans l
  have u := transformOk xs ys f p q h hj len g i (markers r [false]) t (v::rest)
  have w := treeExact false sizeEq b.left keyRoom hr g (t::markers j [false]::[]::v::rest)
  have k := rootInfo false sizeEq b.left keyRoom
  have c := collectOk a.next a.value (tape (treeLog r false z i).gates g) t j v rest
    k.right.left
  exact u.next (w.next c)

theorem columnKey {d i r : Nat} (xs : Signals) (f : Nat → Nat) (j : Nat)
    (q : small d xs) (l : xs.length = 2^r) (keyRoom : K (i+2^r) ≤ d) :
    (column r xs f j i).next+1 = i+2^r := by
  have b := maskSafe xs f j 0 q
  exact (rootInfo false (b.right.trans l) b.left keyRoom).right.right
#print axioms columnOk
#print axioms columnKey
end SatReview.Gen.Hist.VM.Mask
