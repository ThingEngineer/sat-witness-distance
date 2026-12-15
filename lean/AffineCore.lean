import AffineCost
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- The residual program receives the encoded formula, with no hash register.
-- Its success reply contains the complete witness for that formula.
def PacketRuns (c : Clock) (C : Listing) (k : Nat) (d : Clock) (F : RecoveryFn) :=
  (∀ x j y, shrinkingTape (F x j y)) ∧
  ∀ x j y b, j ≤ leading x → y.length ≤ packetClock.bound x.length →
    b.length ≤ c.bound x.length →
    Route C (sliced 0 x y b j (zeros (k+3))) (d.bound x.length)
      (trialReturn C (k+4) j x (F x j y b))

def clipped (F : RecoveryFn) : RecoveryFn :=
  fun x j y b => projection (leading x) (F x j y b)

theorem projectRuns {c d : Clock} {C : Listing} {k : Nat} {F : RecoveryFn}
    (h : PacketRuns c C k d F) :
    PacketRuns c (finish C) k (finishBudget c d).clock (clipped F) := by
  constructor
  · intro x j y b z e
    unfold clipped at e
    cases u : F x j y b with
    | hit w => rw [u] at e; cases e
    | miss t =>
      rw [u] at e
      cases e
      exact h.left x j y b _ u
  · intro x j y b l v t
    have a := h.right x j y b l v t
    have s := resultSize (d:=d) (c:=c) (k:=k+3) l v t a
    have r := shiftRoute (finishParts C).left a
    have p := finishRun C (k+4) j x (F x j y b)
    have e : moved 0 (trialReturn C (k+4) j x (F x j y b)) =
        trialReturn C (k+4) j x (F x j y b) := by
      unfold moved
      rw [Nat.zero_add]
    rw [e] at r
    have u := Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right s 1)
      (6*x.length+2+1)) (2*x.length+1)
    exact (r.join p).weaken (Nat.le_trans
      (Nat.add_le_add_left (Nat.add_le_add_right u 1) _) ((finishBudget c d).covers _))
#print axioms projectRuns
end SatReview.Gen.Hist.VM.Aff
