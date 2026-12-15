import BoostSATReliable
namespace SatReview.Gen.Hist.VM.BoostSAT
open Names Iso
theorem zeros (i j : Nat) : (tally (i+j)).take i = tally i ∧ (tally (i+j)).drop i = tally j := by
  induction i with
  | zero => rw [Nat.zero_add]; exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [Nat.succ_add]
    exact ⟨congrArg (List.cons false) ih.left,ih.right⟩

theorem identical (u : Nat) (f : Event) (k : Nat) (p : 0 < k) :
    BoostSAT.any u f k (tally (k*u)) = f (tally u) := by
  induction k with
  | zero => exact False.elim (Nat.lt_irrefl _ p)
  | succ k ih =>
    rw [BoostSAT.any,Nat.succ_mul,Nat.add_comm,(zeros u (k*u)).left,(zeros u (k*u)).right]
    cases k with
    | zero => cases f (tally u) <;> rfl
    | succ k => rw [ih (Nat.succ_pos _)]; cases f (tally u) <;> rfl

theorem correct (m : Program) (u k : Nat) (p : 0 < k) (y : Bits) (l : fuel m y ≤ u) :
    judge m u k y (tally (k*u)) = (run m y []).fst := by
  unfold judge
  rw [identical _ _ _ p,attempt]
  have e : (tally u).take (fuel m y) = tally (fuel m y) := by
    cases Nat.le.dest l with
    | intro j h => rw [← h]; exact (zeros _ _).left
  rw [e,run,zeroTape]
  rfl

variable {n L j : Nat} {g : CNF n} {s : SelfReduce.Node}
theorem absolute (m : Program) (h : ∀ y, satLanguage y ↔ accepts m y [])
    (u k : Nat) (p : 0 < k) (l : m.clock.bound (SelfReduce.space n L) ≤ u)
    (a : SelfReduce.Live g j s) (b : SelfReduce.Fits n L j s) :
    SelfReduce.valid g (SelfReduce.search n (k*u) (judge m u k) j s (tally (j*(k*u)))) = true := by
  induction j generalizing s with
  | zero => exact SelfReduce.done a
  | succ j ih =>
    rw [SelfReduce.search,Nat.succ_mul,Nat.add_comm,(zeros _ _).left,(zeros _ _).right]
    apply ih _ (SelfReduce.nextFits b _)
    apply SelfReduce.advance a
    rw [correct m u k p _ (Nat.le_trans (monotoneClock m.clock (SelfReduce.queryFits b)) l)]
    exact (h _).symm
#print axioms zeros
#print axioms identical
#print axioms correct
#print axioms absolute
end SatReview.Gen.Hist.VM.BoostSAT
