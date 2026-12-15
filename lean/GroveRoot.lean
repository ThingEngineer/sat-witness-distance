import GroveInvariant
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def treeCode (s : Bool) := each 9 (half s)

theorem singleton (xs : Signals) (h : xs.length = 1) :
    xs = [xs.getD 0 (Gen.inv root)] := by
  cases xs with
  | nil => cases h
  | cons _ xs =>
    cases xs with
    | nil => rfl
    | cons _ _ => cases h

theorem rootInfo {d i r : Nat} {xs : Signals} (s : Bool)
    (sizeEq : xs.length = 2^r) (h : small d xs) (l : K (i+2^r) ≤ d) :
    let a := tree r s xs i
    (levels s xs r i).value = [a.value] ∧ short d a.value ∧ a.next+1 = i+2^r := by
  have b := levelsInv s sizeEq h l r 0 rfl
  have u := singleton _ b.size
  have t := b.fits
  let v := (levels s xs r i).value.getD 0 (Gen.inv root)
  have w : small d [v] := Eq.mp (congrArg (small d) u) t
  exact ⟨u,w.left,b.index⟩

theorem treeExact {d i r : Nat} {xs : Signals} (s : Bool)
    (sizeEq : xs.length = 2^r) (h : small d xs) (l : K (i+2^r) ≤ d)
    (hr : r ≤ d) (g : Bits) (rest : Bank) :
    let a := tree r s xs i
    Good d (treeCode s) (stage g i xs ++ (markers r [false]::rest))
      (stage (tape (treeLog r s xs i).gates g) a.next [a.value] ++ ([]::rest)) := by
  have t := treeWalk s sizeEq h l r 0 rfl g [false] rest
  have b := rootInfo s sizeEq h l
  dsimp only at b t ⊢
  rw [b.left] at t
  rw [treeRecords]
  exact Forge.Walk.exit (stage (tape (logs s xs r i) g) (tree r s xs i).next
    [(tree r s xs i).value]) [] rest t hr
#print axioms singleton
#print axioms rootInfo
#print axioms treeExact
end SatReview.Gen.Hist.VM.Grove
