import SelfReduceRisk
namespace SatReview.Gen.Hist.VM.BoostSAT
open Names Iso
def any (u : Nat) (f : Event) : Nat → Event
  | 0,_ => false
  | k+1,b => f (b.take u) || any u f k (b.drop u)

theorem factor (u : Nat) (f : Event) (k : Nat) :
    failures ((k+1)*u) (BoostSAT.any u f (k+1)) =
      failures (k*u) (BoostSAT.any u f k)*failures u f := by
  let v := k*u
  let g := BoostSAT.any u f k
  have e (a : Bits) (l : a.length = u) :
      coinTotal v (fun b => bit (!BoostSAT.any u f (k+1) (a++b))) =
        failures v g * bit (!f a) := by
    have a1 := coinEq v (fun b => bit (!BoostSAT.any u f (k+1) (a++b)))
      (fun b => bit (!f a)*bit (!g b)) (by
        intro b _
        dsimp only
        rw [BoostSAT.any,(tapeParts a b u l).left,(tapeParts a b u l).right]
        cases f a <;> cases BoostSAT.any u f k b <;> rfl)
    rw [a1,coinScale,Nat.mul_comm]
    rfl
  rw [Nat.succ_mul,Nat.add_comm,failures,coinSplit]
  exact (coinEq _ _ _ e).trans (coinScale _ _ _)

theorem amplify (u : Nat) (f : Event) (a : 2*failures u f ≤ tapes u) (k : Nat) :
    2^k*failures (k*u) (BoostSAT.any u f k) ≤ tapes (k*u) := by
  induction k with
  | zero => rw [Nat.zero_mul,Nat.pow_zero,Nat.one_mul]; exact Nat.le_refl _
  | succ k ih =>
    rw [factor,Nat.succ_mul,tapeMul,Nat.pow_succ,Rank.reassoc,← Rank.reassoc 2,
      Nat.mul_comm 2 (failures _ _),Rank.reassoc _ 2,← Rank.reassoc]
    exact Nat.mul_le_mul ih a

theorem hit (u : Nat) (f : Event) (k : Nat) (b : Bits) (l : b.length = k*u)
    (e : BoostSAT.any u f k b = true) : ∃ a : Bits, a.length = u ∧ f a = true := by
  induction k generalizing b with
  | zero => cases e
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm] at l
    have r := SelfReduce.divide b u _ l
    rw [BoostSAT.any] at e
    cases v : f (b.take u) with
    | true => exact ⟨_,r.left,v⟩
    | false => rw [v] at e; exact ih _ r.right e
#print axioms factor
#print axioms amplify
#print axioms hit
end SatReview.Gen.Hist.VM.BoostSAT
