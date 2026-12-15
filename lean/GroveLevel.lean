import GroveReturnLoop
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def half (s : Bool) := put 8 false ;; each 7 (passPair s) ;; put 7 false ;; each 8 sendBack

def stage (g : Bits) (i : Nat) (xs : Signals) :=
  station g i (stream xs []) [] ++ [markers xs.length [false],[]]

theorem halfOk {d i : Nat} (s : Bool) (k : Nat) (xs : Signals)
    (l : xs.length = k+k) (h : K (i+k) ≤ d) (f : small d xs) (hk : k ≤ d)
    (g : Bits) (r : Bank) :
    let t := level s xs i
    Good d (half s) (stage g i xs ++ r)
      (stage (tape (levelLog s xs i).gates g) t.next t.value ++ r) := by
  let t := level s xs i
  let z := tape (levelLog s xs i).gates g
  let mid := station z t.next [] (stream t.value.reverse [])
  have b := layerReady s k xs l h
  have outLen : t.value.length = k := b.right.left
  have a := write d (station g i (stream xs []) [] ++ [markers (k+k) [false]]) [] r false
  have u := Forge.Walk.exit mid [] (markers k [false]::r) (foldPairs s k xs l h f g [] [false] r) hk
  have v := write d mid [] (markers k [false]::r) false
  have backRun := backWalk t.value.reverse (everyRev (layerSigns s i k xs l))
    (everyRev b.right.right) t.next z [] [false] r
  rw [reverseSize,outLen,reversedTwice] at backRun
  have w := Forge.Walk.exit (station z t.next (stream t.value []) [] ++
    [markers k [false]]) [] r backRun hk
  show Good d (half s) (stage g i xs ++ r) (stage z t.next t.value ++ r)
  rw [stage,stage,l,outLen]
  exact a.next (u.next (v.next w))
#print axioms halfOk
end SatReview.Gen.Hist.VM.Grove
