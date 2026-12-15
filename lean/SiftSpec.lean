import SurveyVotesReached
namespace SatReview.Gen.Hist.VM.Sift
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def raw (f : Nat → Bool) (s k : Nat) := gather (fun i => !(f i)) s k
def selected (f : Nat → Bool) (k : Nat) := gather (keeping k f) 0 k
def nonempty : List Nat → List Nat
  | [] => [0]
  | x::xs => x::xs
theorem fallback (f : Nat → Bool) (k : Nat) (p : 0 < k) :
    nonempty (raw f 0 k) = Sift.selected f k := by
  have h : (raw f 0 k).length + voteTotal k f = k := tallyKeep k f
  rw [Sift.selected,keeping]
  cases e : raw f 0 k with
  | nil =>
    rw [e,List.length_nil,Nat.zero_add] at h
    rw [if_pos h,zeroAlone p]
    rfl
  | cons x xs =>
    rw [e,List.length_cons] at h
    have ne : voteTotal k f ≠ k := by
      intro q
      rw [q,Nat.succ_add] at h
      exact Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_add_left k xs.length)) h.symm
    rw [if_neg ne]
    exact e.symm
def stack : List Nat → Bits → Bits
  | [],t => t
  | x::xs,t => stack xs (true::putNumber x t)
def fits (d : Nat) (xs : List Nat) := ∀ i, i ∈ xs → i ≤ d
theorem length (f : Nat → Bool) (s k : Nat) : (raw f s k).length ≤ k := by
  have h := gatherCount f s k
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h)
#print axioms fallback
#print axioms length
end SatReview.Gen.Hist.VM.Sift
