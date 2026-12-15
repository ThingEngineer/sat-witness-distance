import DirSupport
namespace SatReview.Gen.Hist
open Names
variable {α : Type}

def selects (μ : CountSpace α) := ∀ f k, μ.total f < k*cardinal μ → ∃ a, f a < k

theorem twoSelects : selects boolCount := by
  intro f k h
  have e : f false + f true < k+k := by
    have u : k*cardinal boolCount = k+k := by
      have l : cardinal boolCount = 2 := rfl
      rw [l,Nat.mul_comm,twiceN]
    rw [u] at h
    exact h
  cases Nat.lt_or_ge (f false) k with
  | inl l => exact ⟨false,l⟩
  | inr g =>
    cases Nat.lt_or_ge (f true) k with
    | inl l => exact ⟨true,l⟩
    | inr u => exact False.elim (Nat.not_le_of_gt e (Nat.add_le_add g u))

theorem repeatSelects {μ : CountSpace α} (p : selects μ) (b : α) (n : Nat) :
    selects (repeatCount μ b n) := by
  induction n with
  | zero =>
    intro f k h
    have l : f (fun _ => b) < k*1 := h
    rw [Nat.mul_one] at l
    exact ⟨_,l⟩
  | succ n ih =>
    intro f k h
    let ν := repeatCount μ b n
    have e : cardinal (repeatCount μ b (n+1)) = cardinal ν*cardinal μ :=
      totalConst μ (cardinal ν)
    rw [e,← Rank.reassoc] at h
    cases p (fun a => ν.total (fun v => f (pushSeq a v))) (k*cardinal ν) h with
    | intro a l =>
      cases ih (fun v => f (pushSeq a v)) k l with
      | intro v t => exact ⟨pushSeq a v,t⟩

theorem matrixPositive (d n : Nat) : 0 < cardinal (matrixSpace d n) := by
  unfold matrixSpace rowCount
  rw [repeatCard,repeatCard]
  exact powerPositive (powerPositive (show 0 < cardinal boolCount from by decide) _) _

def noFailure (d n K : Nat) (u : Draw) :=
  (directions d K).total (fun w => failsEither w d n u) = 0

theorem drawExists {d K k : Nat} (p : 0 < k) (room : 2*((K+1)*2)^d < 2^k) :
    ∃ u, noFailure d (64*k) K u := by
  let n := 64*k
  let μ := matrixSpace d n
  let ν := directions d K
  let F := fun w => failsEither w d n
  have a := dirMono (d:=d) (K:=K) (fun v => 2^k*μ.total (F v))
    (fun _ => 2*cardinal μ) (fun _ h => jointTail h p)
  have e := dirCommute μ d K F
  rw [totalScale,totalConst,e,dirCard] at a
  have l := Nat.mul_lt_mul_of_pos_right room (matrixPositive d n)
  rw [Rank.reassoc 2,Nat.mul_comm (_^d),← Rank.reassoc] at l
  have r := Nat.lt_of_le_of_lt a l
  let f := fun u => ν.total (fun w => F w u)
  have q : μ.total f < cardinal μ := by
    cases Nat.lt_or_ge (μ.total f) (cardinal μ) with
    | inl t => exact t
    | inr g => exact False.elim (Nat.not_le_of_gt r (Nat.mul_le_mul_left _ g))
  have m : selects μ := repeatSelects (repeatSelects twoSelects _ _) _ _
  cases m f 1 (by rw [Nat.one_mul]; exact q) with
  | intro u t => exact ⟨u,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t)⟩

#print axioms twoSelects
#print axioms repeatSelects
#print axioms matrixPositive
#print axioms drawExists
end SatReview.Gen.Hist
