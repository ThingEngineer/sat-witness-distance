import BypassLog
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
theorem sumReady {a : Job} {d : Nat} (h : a.Room d) : Trial.Ready d a.circuit.value.fst := by
  rw [Job.wordEq]
  exact readyRev (h.result (Nat.le_refl _)).left

theorem carried {a : Job} {d : Nat} (h : a.Room d) : Trial.Fits d a.circuit.value.snd := by
  cases h.carry (Nat.le_refl _) with
  | intro k b =>
    rw [Job.wireEq,b.left]
    exact plainFits b.right

structure Enough (a : Request) (d : Nat) : Prop where
  constants : K (a.e+2) ≤ d
  keys : K (a.i+13*widthB a) ≤ d
  width : widthB a + 1 ≤ d
  rank : Trial.Ready d a.rank
  body : Trial.Ready d a.body
  size : a.body.length = widthB a
  qb : (Forge.binary a.qb).length ≤ d
  qt : (Forge.binary a.qt).length ≤ d
  word : (Trial.pack a.rank []).length ≤ d
  sum : (Trial.pack (diff a).circuit.value.fst []).length ≤ d
  copy : (Trial.pack a.body []).length ≤ d

variable {a : Request} {d : Nat}
theorem Enough.first (h : Enough a d) : (diff a).Room d :=
  ⟨h.constants,Nat.le_trans (kMono (Nat.add_le_add_left
    (Nat.mul_le_mul_right (widthB a) (by decide : 5 ≤ 13)) a.i)) h.keys,
    h.rank,Nat.le_of_succ_le h.width⟩

theorem Enough.second (h : Enough a d) : (add a).Room d := by
  have b : K (a.i+10*widthB a) ≤ d := Nat.le_trans (kMono (Nat.add_le_add_left
    (Nat.mul_le_mul_right (widthB a) (by decide : 10 ≤ 13)) a.i)) h.keys
  rw [← secondKey] at b
  refine ⟨h.constants,?_,sumReady h.first,?_⟩
  · rw [← Job.indexEq]; exact b
  · rw [addWidth]; exact Nat.le_of_succ_le h.width

theorem Enough.last (h : Enough a d) : (pick a).Room d := by
  refine ⟨carried h.first,?_,h.body,?_,sumReady h.second,?_⟩
  · rw [pickWidth]; exact h.size
  · rw [← Pick.indexEq,nextKey]; exact h.keys
  · rw [pickWidth]; exact Nat.le_of_succ_le h.width
#print axioms sumReady
#print axioms carried
#print axioms Enough.first
#print axioms Enough.second
#print axioms Enough.last
end SatReview.Gen.Hist.VM.Bypass
