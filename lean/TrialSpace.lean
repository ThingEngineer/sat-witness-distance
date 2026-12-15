import TrialPrefix
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
namespace Job
variable {a : Job} {d : Nat}
structure Room (a : Job) (d : Nat) : Prop where
  constants : K (a.e+2) ≤ d
  keys : K (a.keyAt a.w) ≤ d
  inputs : Ready d a.xs
  width : a.w ≤ d

theorem Room.below (h : a.Room d) {j : Nat} (l : j ≤ a.w) :
    K (a.keyAt j) ≤ d :=
  Nat.le_trans (kMono (Nat.add_le_add_left (Nat.mul_le_mul_left 5 l) a.i)) h.keys

theorem Room.carry (h : a.Room d) {j : Nat} (l : j ≤ a.w) :
    ∃ c, a.C j = plain c ∧ K c ≤ d := by
  cases j with
  | zero =>
    show ∃ c, (if a.sub then a.z.one else a.z.zero) = plain c ∧ K c ≤ d
    cases a.sub
    · exact ⟨_,rfl,Start.earlier h.constants⟩
    · exact ⟨_,rfl,h.constants⟩
  | succ j =>
    have t := h.below l
    rw [fresh] at t
    exact ⟨_,a.carryEq j,Start.earlier t⟩

theorem Room.result (h : a.Room d) {j : Nat} (l : j ≤ a.w) :
    Ready d (a.D j) ∧ (a.D j).length = j := by
  induction j with
  | zero => exact ⟨emptyReady _,rfl⟩
  | succ j ih =>
    have t := h.below l
    rw [fresh] at t
    have b := ih (Nat.le_of_succ_le l)
    rw [diffEq,List.length_cons,b.right]
    exact ⟨readyCons (plainFits (Start.earlier (Start.earlier (Start.earlier (Start.earlier t))))) b.left,rfl⟩
end Job
#print axioms Job.Room.below
#print axioms Job.Room.carry
#print axioms Job.Room.result
end SatReview.Gen.Hist.VM.Trial
