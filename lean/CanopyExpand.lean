import CanopyDouble
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def twice := put 8 false ;; each 7 doublePush ;; put 7 false ;; each 8 (put 7 true)

theorem twiceOk {d k : Nat} (h : k+k ≤ d) (g : Bits) (i : Nat) (r : Bank) :
    Good d twice (readyLeaf g i k ++ r) (readyLeaf g i (k+k) ++ r) := by
  let p := station g i [] []
  let t := markers (k+k) [false]
  have a := write d (p++[markers k [false]]) [] r false
  have b := Forge.Walk.exit p [] (t::r) (doubleWalk d g i k [false] r)
    (Nat.le_trans (Nat.le_add_right _ _) h)
  have c := write d p [] (t::r) false
  have u := Forge.Walk.exit (p++[t]) [] r (returnMarks d g i (k+k) [false] r) h
  exact a.next (b.next (c.next u))

theorem powerWalk {d : Nat} (g a : Bits) (i k : Nat) (h : 2^k ≤ d) (v : Bits) (r : Bank) :
    Forge.Walk d 10 twice k
      (readyLeaf g i 1 ++ (a::markers k v::r))
      (readyLeaf g i (2^k) ++ (a::v::r)) := by
  induction k generalizing v with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    rw [timesTwo] at h
    rw [← markersSucc,timesTwo]
    exact (ih (Nat.le_trans (Nat.le_add_right _ _) h) (true::v)).append
      (once (readyLeaf g i (2^k) ++ [a]) v r (twiceOk h g i (a::v::r)))
#print axioms twiceOk
#print axioms powerWalk
end SatReview.Gen.Hist.VM.Canopy
