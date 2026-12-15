import SeriesWire
namespace SatReview.Gen.Hist.VM.Series
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem monotoneTape (a : JobH) (g : Bits) {j k : Nat} (h : j ≤ k) :
    (traceH a g j).length ≤ (traceH a g k).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step t ih =>
    rw [nextTrace]
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) (Cross.rowTape _ _))

theorem shorter (a : JobH) {k : Nat} (h : k ≤ a.maps.length) :
    (encoded a k).length ≤ (encoded a 0).length := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have b := ih (Nat.le_of_succ_le h)
    have u := streamStep a h
    have t : (encoded a k).length = (putMap (item a k).m (encoded a (k+1))).length+1 :=
      congrArg List.length u
    exact Nat.le_trans (mapMonotone _ _) (Nat.le_trans (Nat.le_succ _)
      (Nat.le_trans (Nat.le_of_eq t.symm) b))

theorem partReady {n L : Nat} {a : JobH} {g : Bits} {f : CNF n}
    (h : Valid a g f L) (k : Nat) :
    Trial.Ready (K (part a (k+1)).next) (part a (k+1)).value := by
  have b := outputKeys (invariant h k)
  have e : (item a (k+1)).x = (Rebuild.restored (item a k)).value :=
    congrArg Flow.Data.x (sucData a k)
  have i : (item a (k+1)).i = (Rebuild.restored (item a k)).next :=
    congrArg Flow.Data.i (sucData a k)
  rw [← e,← i] at b
  exact b
#print axioms monotoneTape
#print axioms shorter
#print axioms partReady
end SatReview.Gen.Hist.VM.Series
