import DrawSelect
namespace SatReview.Gen.Hist
open Names
variable {w v : Coeff} {d n : Nat} {u : Draw}

def passOne (X : SignTable) (d n : Nat) (w : Coeff) :=
  n ≤ 16*sumFirst (fun t => isHit (coeffSize d w) (projection X d w t)) n ∧
  normN n (projection X d w) ≤ 16*(n*coeffSize d w)

theorem noFlag (w : Coeff) (h : failsEither w d n u = 0) : passOne (signOf u) d n w := by
  have l : missesNet w d n u ≤ 0 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h)
  have r : tooLarge w d n u ≤ 0 := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h)
  constructor
  · cases Nat.lt_or_ge (16*goodRows w d n u) n with
    | inr g => exact g
    | inl e =>
      unfold missesNet at l
      rw [if_neg (Nat.not_le_of_gt e)] at l
      exact False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ _) l)
  · cases Nat.lt_or_ge (16*(n*coeffSize d w)) (sumEnergy w d n u) with
    | inr g => exact g
    | inl e =>
      unfold tooLarge at r
      rw [if_neg (Nat.not_le_of_gt e)] at r
      exact False.elim (Nat.not_le_of_gt (Nat.zero_lt_succ _) r)

theorem passTransport {X Y : SignTable} (h : passOne X d n w)
    (a : coeffSize d w = coeffSize d v)
    (e : ∀ t, t < n → projection X d w t = projection Y d v t) :
    passOne Y d n v := by
  have g := h.left
  have b := h.right
  rw [a] at g b
  have l := sumCongr (fun t => isHit (coeffSize d v) (projection X d w t))
    (fun t => isHit (coeffSize d v) (projection Y d v t)) n
    (fun i l => congrArg (isHit _) (e i l))
  have r : normN n (projection X d w) = normN n (projection Y d v) :=
    sumCongr _ _ _ (fun i l => congrArg square (e i l))
  rw [l] at g
  rw [r] at b
  exact ⟨g,b⟩

theorem passingDraw (h : noFailure d n (1000*d) u) : netTest (signOf u) n d := by
  intro w hw
  cases dirSupport hw with
  | intro v p =>
    have l := p.right (fun a => failsEither a d n u)
    have g := noFlag v (Nat.eq_zero_of_le_zero (Nat.le_trans l (Nat.le_of_eq h)))
    apply passTransport g
    · apply sumCongr
      intro i hi
      dsimp only
      rw [p.left _ hi true,p.left _ hi false]
    · intro t _
      have a (b : Bool) : projectSide (signOf u) d v t b = projectSide (signOf u) d w t b :=
        sumCongr _ _ _ (fun i l => (p.left _ l _).symm)
      unfold projection
      rw [a,a]

theorem matrixExists {d k : Nat} (p : 0 < k) (room : 2*((1000*d+1)*2)^d < 2^k) :
    ∃ X, netTest X (64*k) d := by
  cases drawExists p room with
  | intro v h => exact ⟨signOf v,passingDraw h⟩

theorem matrixRoom {d L k : Nat} (dp : 0 < d) (l : 5000*d ≤ 2^L)
    (enough : d*L+1 < k) : 2*((1000*d+1)*2)^d < 2^k := by
  have a : (1000*d+1)*2 ≤ 5000*d := by
    have g := Nat.mul_le_mul_left 2 (Nat.add_le_add_left dp (1000*d))
    rw [← Nat.succ_mul,← Rank.reassoc] at g
    rw [Nat.mul_comm]
    exact Nat.le_trans g (Nat.mul_le_mul_right _ (show 2002 ≤ 5000 from by decide))
  have u := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_of_le_left (Nat.le_trans a l) d)
  rw [powerRepeat,Nat.mul_comm L d,Nat.mul_comm 2 (2^(d*L)),← Nat.pow_succ] at u
  have g := Nat.pow_le_pow_of_le_right (show 0 < 2 from by decide) enough
  have v : 2^(d*L+1) < 2^(d*L+1+1) := by
    rw [Nat.pow_succ _ (d*L+1),Nat.mul_comm _ 2,twiceN]
    exact Nat.add_lt_add_left (powPos (d*L+1)) _
  exact Nat.lt_of_le_of_lt u (Nat.lt_of_lt_of_le v g)

#print axioms noFlag
#print axioms passTransport
#print axioms passingDraw
#print axioms matrixExists
#print axioms matrixRoom
end SatReview.Gen.Hist
