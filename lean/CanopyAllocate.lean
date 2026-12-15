import CanopyWalk
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def allocateCode := put 8 false ;; each 7 leaf ;; put 7 false ;; each 8 sendBack

def readyLeaf (g : Bits) (i k : Nat) :=
  station g i [] [] ++ [markers k [false],[]]

theorem allocateOk {d i : Nat} (js : List Nat) (h : K (i+js.length) ≤ d)
    (hk : js.length ≤ d) (g : Bits) (r : Bank) :
    let t := leaves js i
    Good d allocateCode (readyLeaf g i js.length ++ r)
      (Grove.stage (tape (leafLog js i).gates g) t.next t.value ++ r) := by
  let t := leaves js i
  let z := tape (leafLog js i).gates g
  let mid := station z t.next [] (Grove.stream t.value.reverse [])
  have b := leafSigns js h
  have outLen : t.value.length = js.length := (freshList i js).len
  have a := write d (station g i [] [] ++ [markers js.length [false]]) [] r false
  have u := Forge.Walk.exit mid [] (markers js.length [false]::r)
    (leafWalk js h g [] [false] r) hk
  have v := write d mid [] (markers js.length [false]::r) false
  have backRun := backWalk t.value.reverse (everyRev b.left) (everyRev b.right)
    t.next z [] [false] r
  rw [reverseSize,outLen,reversedTwice] at backRun
  have w := Forge.Walk.exit (station z t.next (Grove.stream t.value []) [] ++
    [markers js.length [false]]) [] r backRun hk
  show Good d allocateCode (readyLeaf g i js.length ++ r) (Grove.stage z t.next t.value ++ r)
  rw [Grove.stage,outLen]
  exact a.next (u.next (v.next w))
#print axioms allocateOk
end SatReview.Gen.Hist.VM.Canopy
