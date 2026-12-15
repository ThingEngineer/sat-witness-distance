import GroveForward
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem foldPairs {d i : Nat} (s : Bool) (k : Nat) (xs : Signals)
    (l : xs.length = k+k) (h : K (i+k) ≤ d) (f : small d xs)
    (g v m : Bits) (r : Bank) :
    let t := level s xs i
    Forge.Walk d 7 (passPair s) k
      (station g i (stream xs []) v ++ (markers (k+k) [false]::m::r))
      (station (tape (levelLog s xs i).gates g) t.next [] (stream t.value.reverse v) ++
        ([false]::markers k m::r)) := by
  induction k generalizing xs i g v m with
  | zero =>
    cases xs with
    | nil => exact Forge.Walk.nil _ _ _ _
    | cons _ _ => cases l
  | succ k ih =>
    rw [Nat.succ_add,Nat.add_succ] at l
    cases xs with
    | nil => cases l
    | cons x xs =>
      cases xs with
      | nil => cases l
      | cons y xs =>
        have hi := Nat.le_trans (kMono (Nat.le_add_right _ _)) h
        have a := forward hi s x y f.left f.right.left g (stream xs []) v
          (markers (k+k) [false]) m r
        have eqn : i+(k+1) = i+1+k := by rw [Nat.succ_add,Nat.add_succ]
        rw [eqn] at h
        have b := ih (i:=i+1) xs (Nat.succ.inj (Nat.succ.inj l)) h f.right.right
          (tape (coupleLog s x y i).gates g) (signal (aux i) v) (true::m)
        have z := a.append b
        rw [Nat.add_comm 1,markersSucc] at z
        have u := layerFacts s x y xs i
        dsimp only at u ⊢
        rw [u.left,u.right.left,u.right.right,Start.nilEnd,tapeJoin,revSignal,streamJoin,
          Nat.succ_add,Nat.add_succ]
        exact z
#print axioms foldPairs
end SatReview.Gen.Hist.VM.Grove
