import BoostSATPlan
namespace SatReview.Gen.Hist.VM.BoostSAT
open Names Iso
theorem remove (n a b : Nat) (e : (n+1)*a ≤ (n+1)*b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl h => exact False.elim (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos n)) e)
  | inr h => exact h

theorem chance (m : Program) (h : rp m) (d : Nat)
    {n : Nat} (g : CNF n) (w : Width g) (a : Has g) :
    let L := (putCNF g []).length
    (2^n*d)*failures (supply m d L) (success m d g) ≤ tapes (supply m d L) := by
  let L := (putCNF g []).length
  let t := stage m d L
  let D := judge m (width m L) (calls d L)
  have u := declaredBound g []
  have c := capacity u
  have e := reliable m h (SelfReduce.space L L) (calls d L)
  have r : SelfReduce.Reliable D (SelfReduce.space n L) t (2^calls d L) :=
    ⟨fun y l => e.safe y (Nat.le_trans l c),fun y l => e.rate y (Nat.le_trans l c)⟩
  let F := fun b => SelfReduce.valid g (SelfReduce.search n t D n (SelfReduce.start g) b)
  have q : (2^n*d)*failures (n*t) F ≤ tapes (n*t) := by
    apply remove n
    rw [← Rank.reassoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (amplified u d))
      (Nat.le_trans (SelfReduce.risk w a r) (Nat.mul_le_mul_right _ (Nat.le_succ n)))
  exact padRisk (Nat.mul_le_mul_right t u) (fun b => !F b) q
#print axioms remove
#print axioms chance
end SatReview.Gen.Hist.VM.BoostSAT
