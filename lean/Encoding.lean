import FiniteSAT

/- A concrete self-delimiting bit encoding. A variable list is implicit
   in the unary header which declares precisely 0,...,n−1. -/
namespace SatReview
abbrev Bits := List Bool
variable {n : Nat} {α : Type}

def unary : Nat → Bits → Bits
  | 0, t => false :: t
  | k+1, t => true :: unary k t

def putLit (l : Lit n) (t : Bits) := unary l.idx.val (l.sign :: t)
def putList (put : α → Bits → Bits) : List α → Bits → Bits
  | [], t => false :: t
  | x :: xs, t => true :: put x (putList put xs t)

def putCNF (g : CNF n) (t : Bits) :=
  unary n (putList (putList putLit) g t)

def Delimited (put : α → Bits → Bits) : Prop :=
  ∀ x y s t, put x s = put y t → x = y ∧ s = t

theorem unaryDelimited : Delimited unary := by
  intro x
  induction x with
  | zero =>
    intro y s t h
    cases y with
    | zero => exact ⟨rfl, (List.cons.inj h).right⟩
    | succ y => cases h
  | succ x ih =>
    intro y s t h
    cases y with
    | zero => cases h
    | succ y =>
      have p := ih y s t (List.cons.inj h).right
      exact ⟨congrArg Nat.succ p.left, p.right⟩

theorem indexEq (i j : Fin n) (h : i.val = j.val) : i = j := by
  cases i
  cases j
  cases h
  rfl

theorem litDelimited : Delimited (@putLit n) := by
  intro x y s t h
  cases x with
  | mk i b =>
    cases y with
    | mk j c =>
      have p := unaryDelimited i.val j.val (b :: s) (c :: t) h
      have q := List.cons.inj p.right
      have ij : i = j := indexEq i j p.left
      rw [ij, q.left]
      exact ⟨rfl, q.right⟩

theorem listDelimited (put : α → Bits → Bits) (hp : Delimited put) :
    Delimited (putList put) := by
  intro xs
  induction xs with
  | nil =>
    intro ys s t h
    cases ys with
    | nil => exact ⟨rfl, (List.cons.inj h).right⟩
    | cons y ys => cases h
  | cons x xs ih =>
    intro ys s t h
    cases ys with
    | nil => cases h
    | cons y ys =>
      have p := hp x y (putList put xs s) (putList put ys t) (List.cons.inj h).right
      have q := ih ys s t p.right
      rw [p.left, q.left]
      exact ⟨rfl, q.right⟩

theorem headerUnique {m : Nat} (g : CNF n) (f : CNF m) (s t : Bits)
    (h : putCNF g s = putCNF f t) : n = m :=
  (unaryDelimited n m (putList (putList putLit) g s)
    (putList (putList putLit) f t) h).left

theorem formulaDelimited : Delimited (@putCNF n) := by
  intro g f s t h
  have e := unaryDelimited n n (putList (putList putLit) g s)
    (putList (putList putLit) f t) h
  exact listDelimited _ (listDelimited _ litDelimited) g f s t e.right

theorem headerBound (k : Nat) (t : Bits) : k ≤ (unary k t).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_succ ih

theorem declaredBound (g : CNF n) (t : Bits) : n ≤ (putCNF g t).length :=
  headerBound n _

#print axioms unaryDelimited
#print axioms indexEq
#print axioms litDelimited
#print axioms listDelimited
#print axioms headerUnique
#print axioms formulaDelimited
#print axioms headerBound
#print axioms declaredBound
end SatReview
