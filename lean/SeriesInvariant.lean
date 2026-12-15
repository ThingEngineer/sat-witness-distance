import SeriesSpec
namespace SatReview.Gen.Hist.VM.Series
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
structure Valid {n : Nat} (a : JobH) (g : Bits) (f : CNF n) (L : Nat) : Prop where
  init : Divider.Framed (Flow.plan (item a 0)) g
  height : a.j ≤ Canopy.height f L
  width : a.j ≤ a.n+1
  lens : ∀ k, (a.maps.getD k ⟨0,[]⟩).kept.length ≤ 2^a.j

theorem sucData (a : JobH) (k : Nat) :
    item a (k+1) = Unroll.nextData (item a k) (a.maps.getD (k+1) ⟨0,[]⟩) := by
  unfold item Unroll.nextData Rebuild.restored part
  dsimp only [steps,seqB,op,Nat.add]

variable {n L : Nat} {a : JobH} {g : Bits} {f : CNF n}
theorem invariant (h : Valid a g f L) (k : Nat) :
    Cross.Legal (item a k) (traceH a g k) f L := by
  induction k with
  | zero => exact ⟨h.init,h.height,h.lens 0,h.width⟩
  | succ k ih =>
    rw [sucData,nextTrace]
    exact Unroll.nextOk ih _ (h.lens _)

theorem streamStep (a : JobH) {k : Nat} (l : k < a.maps.length) :
    encoded a k = true::putMap (item a k).m (encoded a (k+1)) := by
  have e (ms : List MapData) (j : Nat) (h : j < ms.length) :
      ms.drop j = ms.getD j ⟨0,[]⟩ :: ms.drop (j+1) := by
    induction j generalizing ms with
    | zero =>
      cases ms with
      | nil => cases h
      | cons _ _ => rfl
    | succ j ih =>
      cases ms with
      | nil => cases h
      | cons m ms => exact ih ms (Nat.le_of_succ_le_succ h)
  rw [encoded,e _ _ l]
  rfl
#print axioms sucData
#print axioms invariant
#print axioms streamStep
end SatReview.Gen.Hist.VM.Series
