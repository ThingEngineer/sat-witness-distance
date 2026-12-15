import UnionDirection
namespace SatReview.Gen.Hist
open Names
variable {K d : Nat} {w : Coeff}
theorem termUnder {i n : Nat} (h : i < n) (f : Nat → Nat) : f i ≤ sumFirst f n := by
  cases isolateAt (f:=f) (g:=f) h (fun _ _ _ => rfl) with
  | intro a e => rw [e.left]; exact Nat.le_add_left _ _

theorem tipSupport (w : Bool → Nat) (h : ∀ b, w b ≤ K) (l : w true = 0 ∨ w false = 0) :
    ∃ v, (∀ b, w b = v b) ∧ ∀ f, f v ≤ (symbolCount K).total f := by
  cases l with
  | inl e =>
    refine ⟨tip false (w false),?_,?_⟩
    · intro b; cases b
      · rfl
      · exact e
    · intro f
      exact Nat.le_trans (Nat.le_add_right _ (f (tip true (w false))))
        (termUnder (Nat.succ_le_succ (h false)) (fun j => f (tip false j)+f (tip true j)))
  | inr e =>
    refine ⟨tip true (w true),?_,?_⟩
    · intro b; cases b
      · exact e
      · rfl
    · intro f
      exact Nat.le_trans (Nat.le_add_left _ (f (tip false (w true))))
        (termUnder (Nat.succ_le_succ (h true)) (fun j => f (tip false j)+f (tip true j)))

theorem dirSupport (h : direction d K w) :
    ∃ v, (∀ i, i < d → ∀ b, w i b = v i b) ∧
      ∀ f, f v ≤ (directions d K).total f := by
  induction d generalizing w with
  | zero =>
    exact ⟨fun _ => tip false 0,fun i l => False.elim (Nat.not_lt_zero _ l),fun _ => Nat.le_refl _⟩
  | succ d ih =>
    have g : direction d K (fun i => w (i+1)) :=
      ⟨fun i l => h.left _ (Nat.succ_lt_succ l),fun i l => h.right _ (Nat.succ_lt_succ l)⟩
    cases tipSupport (w 0) (h.left 0 (Nat.zero_lt_succ _)) (h.right 0 (Nat.zero_lt_succ _)) with
    | intro a u =>
      cases ih g with
      | intro v q =>
        refine ⟨pushSeq a v,?_,?_⟩
        · intro i l
          cases i with
          | zero => exact u.left
          | succ i => exact q.left _ (Nat.lt_of_succ_lt_succ l)
        · intro f
          exact Nat.le_trans (q.right (fun b => f (pushSeq a b)))
            (u.right (fun x => (directions d K).total (fun b => f (pushSeq x b))))

theorem pushDir {j : Nat} (l : j < K+1) (b : Bool) (g : direction d K w) :
    direction (d+1) K (pushSeq (tip b j) w) := by
  constructor
  · intro i hi a
    cases i with
    | zero =>
      cases a <;> cases b <;> first | exact Nat.zero_le _ | exact Nat.le_of_lt_succ l
    | succ i => exact g.left _ (Nat.lt_of_succ_lt_succ hi) _
  · intro i hi
    cases i with
    | zero =>
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    | succ i => exact g.right _ (Nat.lt_of_succ_lt_succ hi)

theorem dirMono (f g : Coeff → Nat) (h : ∀ v, direction d K v → f v ≤ g v) :
    (directions d K).total f ≤ (directions d K).total g := by
  induction d generalizing f g with
  | zero => exact h _ ⟨fun _ l => False.elim (Nat.not_lt_zero _ l),
      fun _ l => False.elim (Nat.not_lt_zero _ l)⟩
  | succ d ih =>
    apply firstMono
    intro i l
    exact Nat.add_le_add (ih _ _ (fun v hv => h _ (pushDir l false hv)))
      (ih _ _ (fun v hv => h _ (pushDir l true hv)))

#print axioms termUnder
#print axioms tipSupport
#print axioms dirSupport
#print axioms pushDir
#print axioms dirMono
end SatReview.Gen.Hist
