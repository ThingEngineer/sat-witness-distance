import ScoreSpread
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {z : Word (owners d).length} {p : Chance} {base : Input}

theorem bandTranslate {N M a b : Nat} (e : Nat) (t : a+M = N+b) :
    band N e a = band M e b := by
  have u : a+e < N ↔ b+e < M := by
    have h : M+(a+e) = N+(b+e) := by rw [← Nat.add_assoc,Nat.add_comm M a,t,Nat.add_assoc]
    constructor
    · intro l
      have q := Nat.add_lt_add_left l M
      rw [h,Nat.add_comm M N] at q
      exact Rank.cancelLt q
    · intro l
      have q := Nat.add_lt_add_left l N
      rw [← h,Nat.add_comm N M] at q
      exact Rank.cancelLt q
  have v : N+e < a ↔ M+e < b := by
    have h : b+(N+e) = a+(M+e) := by rw [← Nat.add_assoc,Nat.add_comm b N,← t,Nat.add_assoc]
    constructor
    · intro l
      have q := Nat.add_lt_add_left l b
      rw [h,Nat.add_comm b a] at q
      exact Rank.cancelLt q
    · intro l
      have q := Nat.add_lt_add_left l a
      rw [← h,Nat.add_comm a b] at q
      exact Rank.cancelLt q
  unfold band
  cases Nat.lt_or_ge (a+e) N with
  | inl l => rw [if_pos l,if_pos (u.mp l)]
  | inr l =>
    have t₁ := fun (q : a+e < N) => Nat.not_le_of_gt q l
    rw [if_neg t₁,if_neg (fun q => t₁ (u.mpr q))]
    cases Nat.lt_or_ge (N+e) a with
    | inl h => rw [if_pos h,if_pos (v.mp h)]
    | inr h =>
      have t₂ := fun (q : N+e < a) => Nat.not_le_of_gt q h
      rw [if_neg t₂,if_neg (fun q => t₂ (v.mpr q))]

structure ScoreAssembly (p : Chance) (d : Input) (z : Word (owners d).length)
    (m n D L N : Nat) (w : Nat → Nat → Nat) : Prop where
  rows : 0 < m
  cols : 0 < n
  width : 0 < L
  size : markScale p*(D^10*2)*8 ≤ L
  volume : (m*n)^square L = 2^(d.r-1)
  split : ∀ j, j < 2^(d.r-1) →
    cachedLoss d z (2*j) + N = (owners d).length +
      sumFirst (fun i => w i (unpackBlocks (m*n) (square L) j i)) (square L)
  grid : ∀ i, i < square L → ∃ k W,
    PaperBounds D k W (errorCap d + errorCap d) (w i) (rectangle (m*n) n) ((m*n)*(m*n))

def assembled (p : Chance) (base : Input) :=
  ∀ x, shrinking p base x → threshold base ≤ x.snd →
    ∀ z, ∃ m n D L N w, ScoreAssembly p (atStage base x) z m n D L N w

theorem assembledBlocks (h : assembled p base) : blockFamily p base := by
  intro x a u z
  cases h x a u z with
  | intro m t => cases t with
    | intro n t => cases t with
      | intro D t => cases t with
        | intro L t => cases t with
          | intro N t => cases t with
            | intro w v =>
              refine ⟨Nat,addresses (m*n),0,L,D^10,N,w,concreteBlocks
                (Nat.mul_pos v.rows v.cols) v.volume (fun j hj => bandTranslate _ (v.split j hj))
                v.width v.size ?_⟩
              intro i hi
              cases v.grid i hi with
              | intro k r => cases r with
                | intro W b => exact spreadByGrid v.rows v.cols b

theorem fromAssembly (a : Randomized (uniqueOn restricted3) p) :
    ∃ m, uniqueCorrect m p ∧ ∀ base (g : CNF base.n),
      (∀ b v, votedWitness p m base g b = some v → Sat g v) ∧
      (LayoutOK base → Legal base g → base.maps = [] → assembled p base → Unique g →
        AtLeast 15 16 (coinBudget p m base)
          (fun b => ∃ v, votedWitness p m base g b = some v)) := by
  cases fromBlocks a with
  | intro m h =>
    refine ⟨m,h.left,?_⟩
    intro base g
    have t := h.right base g
    exact ⟨t.left,fun o l z u => t.right o l z (assembledBlocks u)⟩
#print axioms bandTranslate
#print axioms assembledBlocks
#print axioms fromAssembly
end SatReview.Gen.Hist
