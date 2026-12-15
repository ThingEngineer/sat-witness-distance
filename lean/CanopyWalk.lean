import CanopyLeaf
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
theorem leafWalk {d i : Nat} (js : List Nat) (h : K (i+js.length) ≤ d)
    (g v b : Bits) (r : Bank) :
    let t := leaves js i
    Forge.Walk d 7 leaf js.length
      (station g i [] v ++ (markers js.length [false]::b::r))
      (station (tape (leafLog js i).gates g) t.next [] (Grove.stream t.value.reverse v) ++
        ([false]::markers js.length b::r)) := by
  induction js generalizing i g v b with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons j js ih =>
    have hi := Nat.le_trans (kMono (Nat.le_add_right _ _)) h
    have t : i+1+js.length = i+(j::js).length := by
      rw [Nat.succ_add,List.length_cons,Nat.add_succ]
    have a := leafOk hi g [] v (markers js.length [false]) b r
    have u := ih (i:=i+1) (by rw [t]; exact h)
      (pushGate (.alloc (liftA (aux i))) g) (signal (aux i) v) (true::b)
    have w := a.append u
    rw [Nat.add_comm 1,markersSucc] at w
    have f := leafCons j i js
    dsimp only at f ⊢
    rw [f.left,f.right.left,f.right.right,Start.nilEnd,tapeJoin,revSignal,streamJoin]
    exact w
#print axioms leafWalk
end SatReview.Gen.Hist.VM.Canopy
