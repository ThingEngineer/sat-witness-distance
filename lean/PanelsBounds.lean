import PanelsSpec
namespace SatReview.Gen.Hist.VM.Panels
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem pendingGrows (xs : Signals) (u : Bits) : u.length ≤ (pending xs u).length := by
  induction xs generalizing u with
  | nil => exact Nat.le_refl _
  | cons x _ ih =>
    have e := ih (token (outKey x) u)
    have h : u.length ≤ (token (outKey x) u).length := by
      rw [token,List.length_cons,packetLen]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)
    exact Nat.le_trans h e
theorem pendingSize (xs : Signals) (u : Bits) :
    (pending xs u).length+1 = (outputBits xs []).length+u.length := by
  induction xs generalizing u with
  | nil => rw [outputBits,List.length_cons,List.length_nil,Nat.add_comm 1]; rfl
  | cons x xs ih =>
    rw [pending,ih,outputLen,token,List.length_cons,packetLen]
    rw [Nat.add_comm (2*_+1) (outputBits xs []).length, Nat.add_assoc (outputBits xs []).length _ 1,
      Nat.add_assoc (outputBits xs []).length, Nat.add_right_comm (2*_+1) 1 u.length]
theorem sameSize (xs : Signals) :
    (pending xs [false]).length = (outputBits xs []).length :=
  Nat.succ.inj (pendingSize xs [false])
theorem strip (xs : Signals) (g : Bits) :
    (outputBits xs []).length ≤ (outputBits xs g).length := by
  induction xs with
  | nil => exact Nat.succ_le_succ (Nat.zero_le _)
  | cons x xs ih =>
    rw [outputLen,outputLen]
    exact Nat.succ_le_succ (Nat.add_le_add_left ih _)
def start (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank) :=
  Duplex.entry b xs i c g y u [] ([]::r)
def finish (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank) :=
  Duplex.entry b [] (Panels.done b xs i c).next 0 (printed b xs i c g) y (written b xs i c u) [] ([]::r)
#print axioms pendingGrows
#print axioms pendingSize
#print axioms sameSize
#print axioms strip
end SatReview.Gen.Hist.VM.Panels
