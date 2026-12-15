import RetainItem
namespace SatReview.Gen.Hist.VM.Retain
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Sift
theorem scan {d : Nat} (f : Nat → Bool) (s k n : Nat) (t : Bits) (r : Bank) (l : s+k ≤ d) :
    Forge.Walk d 0 Retain.step k (Sift.desk k (Sift.stream f s k) s t (Roster.ticks n) r)
      (Sift.desk 0 [] (s+k) (stack (gather f s k) t) (Roster.ticks (n+(gather f s k).length)) r) := by
  induction k generalizing s n t with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    have a : s+1+k ≤ d := by rw [Nat.succ_add]; exact l
    have h := Nat.le_trans (Nat.le_add_right s (k+1)) l
    rw [streamNext,gather]
    cases e : f s with
    | false =>
      rw [if_neg (by decide : ¬ false = true)]
      have u := (discard k (Sift.stream f (s+1) k) t (Roster.ticks n) r h).append (ih (s+1) n t a)
      rw [Nat.add_comm 1,Nat.succ_add] at u
      exact u
    | true =>
      rw [if_pos (show true = true from rfl),stack,List.length_cons]
      have u := (retain k (Sift.stream f (s+1) k) t (Roster.ticks n) r h).append
        (ih (s+1) (n+1) (true::putNumber s t) a)
      rw [Nat.add_comm 1,Nat.succ_add,Nat.succ_add n] at u
      exact u

#print axioms scan
end SatReview.Gen.Hist.VM.Retain
