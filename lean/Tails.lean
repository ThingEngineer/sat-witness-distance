import KeepHalf
namespace SatReview.Gen.Hist
open Names
-- Count a pair once when at least one anchor choice is rejected.
def lostPairs (keep : Nat → Bool) : Nat → Nat → Nat
  | _,0 => 0
  | j,k+1 => bit (!(keep (2*j) && keep (2*j+1))) + lostPairs keep (j+1) k

theorem lostExact (keep : Nat → Bool)
    (h : ∀ j, keep (2*j) = true ∨ keep (2*j+1) = true) (s k : Nat) :
    (gather keep (2*s) (2*k)).length + lostPairs keep s k = 2*k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have a := ih (s+1)
    rw [Nat.mul_succ 2 s] at a
    rw [Nat.mul_succ 2 k,gather,gather,lostPairs]
    have b := h s
    cases x : keep (2*s) <;> cases y : keep (2*s+1)
    · rw [x,y] at b
      cases b with
      | inl e => cases e
      | inr e => cases e
    · rw [if_neg (by decide),if_pos rfl,List.length_cons,Nat.succ_add,
        Nat.add_comm (bit _)]
      exact congrArg (fun x => x+2) a
    · rw [if_pos rfl,if_neg (by decide),List.length_cons,Nat.succ_add,
        Nat.add_comm (bit _)]
      exact congrArg (fun x => x+2) a
    · rw [if_pos rfl,if_pos rfl,List.length_cons,List.length_cons,Nat.succ_add,Nat.succ_add,Nat.add_comm (bit _)]
      exact congrArg (fun x => x+2) a

variable {d : Input} {bar : Input → Nat}
theorem periodSize (o : LayoutOK d) : 2^d.r = 2*2^(d.r-1) := by
  have h := widthSplit (r:=1) o.pos
  rw [Nat.add_comm] at h
  exact (congrArg (fun k : Nat => 2^k) h.symm).trans
    ((Nat.pow_succ _ _).trans (Nat.mul_comm _ _))

theorem deletedPairs (o : LayoutOK d) (above : (owners d).length ≤ bar d)
    (z : Word (owners d).length) :
    2^d.r - (selected (cut cachedLoss bar) d z).length =
      lostPairs (cut cachedLoss bar d z) 0 (2^(d.r-1)) := by
  have e : (selected (cut cachedLoss bar) d z).length +
      lostPairs (cut cachedLoss bar d z) 0 (2^(d.r-1)) = 2^d.r := by
    unfold selected
    rw [periodSize o]
    exact lostExact _ (oneKept o above z) 0 _
  exact (congrArg (fun n => n-(selected (cut cachedLoss bar) d z).length) e.symm).trans
    (Rank.subtractPrefix _ _)

#print axioms lostExact
#print axioms periodSize
#print axioms deletedPairs
end SatReview.Gen.Hist
