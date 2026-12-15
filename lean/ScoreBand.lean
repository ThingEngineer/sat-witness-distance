import ProductGap
namespace SatReview.Gen.Hist
open Names
variable {X : Type} {n i a b : Nat}
def band (N e a : Nat) := if a+e < N then 0 else if N+e < a then 2 else 1

theorem bandTwo (N e a : Nat) : band N e a ≤ 2 := by
  unfold band
  cases Nat.lt_or_ge (a+e) N with
  | inl h => rw [if_pos h]; decide
  | inr h =>
    rw [if_neg (fun l => Nat.not_le_of_gt l h)]
    cases Nat.lt_or_ge (N+e) a with
    | inl t => rw [if_pos t]; decide
    | inr t => rw [if_neg (fun l => Nat.not_le_of_gt l t)]; decide

theorem bandMono (N e : Nat) (h : a ≤ b) : band N e a ≤ band N e b := by
  unfold band
  cases Nat.lt_or_ge (a+e) N with
  | inl t => rw [if_pos t]; exact Nat.zero_le _
  | inr t =>
    have r := Nat.le_trans t (Nat.add_le_add_right h e)
    rw [if_neg (fun l => Nat.not_le_of_gt l t),if_neg (fun l => Nat.not_le_of_gt l r)]
    cases Nat.lt_or_ge (N+e) a with
    | inl v => rw [if_pos v,if_pos (Nat.lt_of_lt_of_le v h)]; exact Nat.le_refl _
    | inr v =>
      rw [if_neg (fun l => Nat.not_le_of_gt l v)]
      cases Nat.lt_or_ge (N+e) b with
      | inl w => rw [if_pos w]; decide
      | inr w => rw [if_neg (fun l => Nat.not_le_of_gt l w)]; decide

theorem bandOne {N e : Nat} (h : band N e a = 1) : N ≤ a+e ∧ a ≤ N+e := by
  unfold band at h
  cases Nat.lt_or_ge (a+e) N with
  | inl t => rw [if_pos t] at h; cases h
  | inr t =>
    rw [if_neg (fun l => Nat.not_le_of_gt l t)] at h
    cases Nat.lt_or_ge (N+e) a with
    | inl v => rw [if_pos v] at h; cases h
    | inr v => exact ⟨t,v⟩

theorem shiftOne (f g : Nat → Nat) (l : i < n) (same : ∀ j, j ≠ i → f j = g j) :
    sumFirst f n + g i = sumFirst g n + f i := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n ih =>
    rw [sumFirst,sumFirst]
    cases Nat.lt_or_ge i n with
    | inl u =>
      rw [same n (Nat.ne_of_lt u).symm,Nat.add_right_comm,Nat.add_right_comm (sumFirst g n),
        ih u]
    | inr u =>
      have a := Nat.le_antisymm (Nat.le_of_lt_succ l) u
      rw [sumCongr f g n (fun j t => same j (Nat.ne_of_lt (Nat.lt_of_lt_of_le t u))),
        a,Nat.add_right_comm]

def scoreBand (n N e : Nat) (w : Nat → X → Nat) (x : Nat → X) :=
  band N e (sumFirst (fun i => w i (x i)) n)

theorem monotoneScores (n N e : Nat) (w : Nat → X → Nat) :
    monotoneBlocks n w (scoreBand n N e w) := by
  intro i _ x y h l
  apply bandMono
  apply firstMono
  intro j _
  cases decEq j i with
  | isTrue t => cases t; exact l
  | isFalse t => exact Nat.le_of_eq (congrArg (w j) (h j t))

theorem thinScores (n N e : Nat) (w : Nat → X → Nat) :
    narrowSlices (e+e) n w (scoreBand n N e w) := by
  intro i hi G t x y p q
  let f := fun j => w j (G x j)
  let g := fun j => w j (G y j)
  have h : sumFirst f n + w i y = sumFirst g n + w i x := by
    have u := shiftOne f g hi (fun j l => congrArg (w j) (t.right j l x y))
    have v : f i = w i x := congrArg _ (t.left x)
    have z : g i = w i y := congrArg _ (t.left y)
    rw [v,z] at u
    exact u
  have r : delta (sumFirst f n) (sumFirst g n) ≤ e+e := by
    apply underDelta
    · rw [← Nat.add_assoc]
      exact Nat.le_trans (bandOne p).right (Nat.add_le_add_right (bandOne q).left _)
    · rw [← Nat.add_assoc]
      exact Nat.le_trans (bandOne q).right (Nat.add_le_add_right (bandOne p).left _)
  rw [← deltaShift _ _ (sumFirst g n),Nat.add_comm (w i x),← h,
    Nat.add_comm (w i y),deltaShift]
  exact r
#print axioms bandTwo
#print axioms bandMono
#print axioms bandOne
#print axioms shiftOne
#print axioms monotoneScores
#print axioms thinScores
end SatReview.Gen.Hist
