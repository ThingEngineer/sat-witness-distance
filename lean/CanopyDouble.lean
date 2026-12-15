import CanopyAllocate
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def doublePush := put 8 true ;; put 8 true

theorem doubleWalk (d : Nat) (g : Bits) (i k : Nat) (v : Bits) (r : Bank) :
    Forge.Walk d 7 doublePush k
      (station g i [] [] ++ (markers k v::[false]::r))
      (station g i [] [] ++ (v::markers (k+k) [false]::r)) := by
  induction k generalizing v with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    let p := station g i [] []
    let t := markers (k+k) [false]
    have f := (write d (p++[v]) t r true).next (write d (p++[v]) (true::t) r true)
    rw [← markersSucc,Nat.succ_add,Nat.add_succ]
    exact (ih (true::v)).append (once p v (t::r) f)

theorem returnMarks (d : Nat) (g : Bits) (i k : Nat) (v : Bits) (r : Bank) :
    Forge.Walk d 8 (put 7 true) k
      (station g i [] [] ++ ([false]::markers k v::r))
      (station g i [] [] ++ (markers k [false]::v::r)) := by
  induction k generalizing v with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    let p := station g i [] []
    let t := markers k [false]
    rw [← markersSucc k v]
    exact (ih (true::v)).append (once (p++[t]) v r (write d p t (v::r) true))
#print axioms doubleWalk
#print axioms returnMarks
end SatReview.Gen.Hist.VM.Canopy
