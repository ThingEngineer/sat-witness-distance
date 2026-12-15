import SiftPush
namespace SatReview.Gen.Hist.VM.Sift
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def stream (f : Nat → Bool) (s k : Nat) := serialize k (fun i => f (s+i))
theorem streamNext (f : Nat → Bool) (s k : Nat) :
    stream f s (k+1) = f s::stream f (s+1) k := by
  rw [stream,serialize,stream,Nat.add_zero]
  apply congrArg (List.cons _)
  apply Direct.serialEq
  intro i _
  rw [Nat.succ_add,Nat.add_succ]
theorem scan {d : Nat} (f : Nat → Bool) (s k n : Nat) (t : Bits) (r : Bank) (l : s+k ≤ d) :
    Forge.Walk d 0 step k (desk k (stream f s k) s t (Roster.ticks n) r)
      (desk 0 [] (s+k) (stack (raw f s k) t) (Roster.ticks (n+(raw f s k).length)) r) := by
  induction k generalizing s n t with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    have a : s+1+k ≤ d := by rw [Nat.succ_add]; exact l
    have h := Nat.le_trans (Nat.le_add_right s (k+1)) l
    rw [streamNext,raw,gather]
    cases e : f s with
    | true =>
      rw [if_neg (by decide : ¬ (!true) = true)]
      have u := (yes k (stream f (s+1) k) t (Roster.ticks n) r h).append (ih (s+1) n t a)
      rw [Nat.add_comm 1,Nat.succ_add] at u
      exact u
    | false =>
      rw [if_pos (show (!false) = true from rfl),stack,List.length_cons]
      have u := (no k (stream f (s+1) k) t (Roster.ticks n) r h).append
        (ih (s+1) (n+1) (true::putNumber s t) a)
      rw [Nat.add_comm 1,Nat.succ_add,Nat.succ_add n] at u
      exact u
#print axioms streamNext
#print axioms scan
end SatReview.Gen.Hist.VM.Sift
