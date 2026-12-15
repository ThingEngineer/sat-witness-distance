import CharacterSum
namespace SatReview.Gen.Hist.Walsh
open Names
theorem chiMean {k a : Nat} (l : a < 2^k) (ne : a ≠ 0) :
    total (chi k a) (2^k) = num 0 := by
  induction k generalizing a with
  | zero => exact False.elim (ne (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)))
  | succ k ih =>
    rw [Nat.pow_succ,gridTotal]
    refine (totalCong _ _ _ (fun r _ => chiPair k a r)).trans ?_
    cases decEq (a%2) 0 with
    | isTrue e =>
      have u : a/2 ≠ 0 := by
        intro h
        have t := qrDecomp a 2
        rw [e,h,Nat.mul_zero] at t
        exact ne t.symm
      have z := totalCong (fun r => if a%2 = 0 then num 2*chi k (a/2) r else num 0) (fun r => num 2*chi k (a/2) r) (2^k) (fun r _ => if_pos e)
      exact z.trans ((totalMul _ _ _).trans (by rw [ih (halves l) u,mz]))
    | isFalse e =>
      have z := totalCong (fun r => if a%2 = 0 then num 2*chi k (a/2) r else num 0) (fun _ => num 0) (2^k) (fun _ _ => if_neg e)
      exact z.trans ((totalConst _ _).trans (mz _))

theorem uncorrelated {k a b : Nat} (x : a < 2^k) (y : b < 2^k) (e : a ≠ b) :
    total (fun t => chi k a t*chi k b t) (2^k) = num 0 :=
  (totalCong _ _ _ (fun t _ => chiProduct k a b t)).trans
    (chiMean (joinBound _ _ _) (fun h => e (joinCancel x y h)))
#print axioms chiMean
#print axioms uncorrelated
end SatReview.Gen.Hist.Walsh
