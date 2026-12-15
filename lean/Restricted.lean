import Encoding

namespace SatReview
variable {n : Nat}

def Triple (c : Clause n) : Prop :=
  ∃ l m r, c = [l,m,r] ∧ l.idx ≠ m.idx ∧ l.idx ≠ r.idx ∧ m.idx ≠ r.idx

def SameSigned (c d : Clause n) := ∀ l, l ∈ c ↔ l ∈ d
def Uses (i : Fin n) (c : Clause n) : Prop := ∃ l, l ∈ c ∧ l.idx = i
def Shows (g : CNF n) (i : Fin n) (b : Bool) := ∃ c, c ∈ g ∧ Lit.mk i b ∈ c

def containsVar (i : Fin n) : Clause n → Bool
  | [] => false
  | l :: ls => (l.idx.val == i.val) || containsVar i ls

def degree (i : Fin n) : CNF n → Nat
  | [] => 0
  | c :: cs => bit (containsVar i c) + degree i cs

-- Each clause occurrence has its own vertex, even after deletion.
abbrev Vertex (g : CNF n) := Sum (Fin n) (Fin g.length)
def Live (g : CNF n) (drop : Option (Fin n)) : Vertex g → Prop
  | .inl i => drop ≠ some i
  | .inr _ => True

def Edge (g : CNF n) : Vertex g → Vertex g → Prop
  | .inl i, .inr j => Uses i (g.get j)
  | .inr j, .inl i => Uses i (g.get j)
  | _, _ => False

inductive Walk (g : CNF n) (drop : Option (Fin n)) (x : Vertex g) : Vertex g → Prop
  | start : Live g drop x → Walk g drop x x
  | step {y z} : Walk g drop x y → Edge g y z → Live g drop z → Walk g drop x z

def Connected (g : CNF n) (drop : Option (Fin n)) :=
  ∀ x y, Live g drop x → Live g drop y → Walk g drop x y

structure ClassC (g : CNF n) : Prop where
  odd : ∃ k, n = k+k+1
  triples : ∀ c, c ∈ g → Triple c
  distinct : ∀ i j, SameSigned (g.get i) (g.get j) → i = j
  signs : ∀ i b, Shows g i b
  occ : ∀ i, 3 ≤ degree i g ∧ degree i g ≤ 7
  full : Connected g none
  deletion : ∀ i, Connected g (some i)

theorem classWidth (g : CNF n) (h : ClassC g) : Width g := by
  intro c hc
  cases h.triples c hc with
  | intro l h1 =>
    cases h1 with
    | intro m h2 =>
      cases h2 with
      | intro r h3 =>
        rw [h3.left]
        exact Nat.le_refl 3

theorem walkLive (g : CNF n) (d : Option (Fin n)) (x y : Vertex g)
    (h : Walk g d x y) : Live g d y := by
  cases h with
  | start hx => exact hx
  | step _ _ hz => exact hz

theorem deletedUnreachable (g : CNF n) (i : Fin n) (x : Vertex g) :
    ¬ Walk g (some i) x (.inl i) := by
  intro w
  exact walkLive g (some i) x _ w rfl

theorem clausesRemain (g : CNF n) (h : ClassC g) (i : Fin n)
    (j k : Fin g.length) : Walk g (some i) (.inr j) (.inr k) :=
  h.deletion i _ _ True.intro True.intro

#print axioms classWidth
#print axioms walkLive
#print axioms deletedUnreachable
#print axioms clausesRemain
end SatReview
