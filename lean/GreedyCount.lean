import ThreeFactors
namespace SatReview.Gen.Hist.Walsh
open Names
-- Count all ordered triples of earlier labels, padded with the zero label.
def blocked (k i : Nat) (v : Nat → Nat) (r : Nat) :=
  sumFirst (fun a => sumFirst (fun b => sumFirst (fun c =>
    hit r (triple k v a b c)) (i+1)) (i+1)) (i+1)

def triples (d : Nat) := d*(d*d)

theorem blockedMass (k i : Nat) (v : Nat → Nat) :
    sumFirst (blocked k i v) (2^k) = triples (i+1) := by
  unfold blocked
  rw [transpose]
  refine (sumCongr _ (fun _ => (i+1)*(i+1)) _ ?_).trans (addConst _ _)
  intro a _
  rw [transpose]
  refine (sumCongr _ (fun _ => i+1) _ ?_).trans (addConst _ _)
  intro b _
  rw [transpose]
  refine (sumCongr _ (fun _ => 1) _ ?_).trans ((addConst _ _).trans (Nat.mul_one _))
  intro c _
  rw [hitSum,if_pos (show triple k v a b c < 2^k from joinBound _ _ _)]

theorem unblocked {k i r : Nat} {v : Nat → Nat} (h : blocked k i v r = 0) :
    avoidsTriple k i v r := by
  intro a b c ha hb hc e
  have u := termUnder (Nat.lt_succ_of_le ha)
    (fun a => sumFirst (fun b => sumFirst (fun c => hit r (triple k v a b c)) (i+1)) (i+1))
  have t := termUnder (Nat.lt_succ_of_le hb)
    (fun b => sumFirst (fun c => hit r (triple k v a b c)) (i+1))
  have q := termUnder (Nat.lt_succ_of_le hc) (fun c => hit r (triple k v a b c))
  have z : hit r (triple k v a b c) ≤ 0 :=
    Nat.le_trans q (Nat.le_trans t (Nat.le_trans u (Nat.le_of_eq h)))
  rw [e,yesHit] at z
  exact Nat.not_succ_le_zero _ z

def freeIndex (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let j := freeIndex f n
    if j < n then j else if f n = 0 then n else n+1

theorem freeScan (f : Nat → Nat) (n : Nat) :
    (freeIndex f n < n ∧ f (freeIndex f n) = 0) ∨
    (n ≤ freeIndex f n ∧ n ≤ sumFirst f n) := by
  induction n with
  | zero => exact Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    rw [freeIndex]
    dsimp only
    cases ih with
    | inl h =>
      rw [if_pos h.left]
      exact Or.inl ⟨Nat.lt_trans h.left (Nat.lt_succ_self _),h.right⟩
    | inr h =>
      rw [if_neg (fun l => Nat.not_le_of_gt l h.left)]
      cases Nat.eq_zero_or_pos (f n) with
      | inl e =>
        rw [if_pos e]
        exact Or.inl ⟨Nat.lt_succ_self _,e⟩
      | inr e =>
        rw [if_neg (Ne.symm (Nat.ne_of_lt e)),sumFirst]
        exact Or.inr ⟨Nat.le_refl _,Nat.add_le_add h.right e⟩

theorem freeFound {f : Nat → Nat} {n : Nat} (h : sumFirst f n < n) :
    freeIndex f n < n ∧ f (freeIndex f n) = 0 := by
  cases freeScan f n with
  | inl t => exact t
  | inr t => exact False.elim (Nat.not_le_of_gt h t.right)
#print axioms blockedMass
#print axioms unblocked
#print axioms freeScan
#print axioms freeFound
end SatReview.Gen.Hist.Walsh
