import Loop
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {g : CNF d.n} {p : Rule} {a : Answers} {B : Nat}
def cap (B : Nat) (d : Input) := d.n*(B+B)
def finalState (B : Nat) (p : Rule) (a : Answers) (d : Input) :=
  drive p a (cap B d) d

theorem initialChain {r k x : Nat} (h : Chain r [] k x) : k = x := by
  cases h
  rfl

theorem startSize (l : Legal d g) (start : d.maps = []) : d.limit = 2^d.n := by
  have h := l.maps
  rw [start] at h
  exact initialChain h

theorem twoInitial (d : Input) : 2 ≤ 2^d.n := by
  unfold Input.n
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.le_refl (1*2)) (Nat.mul_le_mul_right 2 (powPos _))

-- No correctness assumption on answers in the history and search size bound.
theorem stopped (l : Legal d g) (start : d.maps = []) (pos : 0 < B)
    (speed : Fast B p a d) :
    (finalState B p a d).maps.length < cap B d ∧
    (finalState B p a d).limit < threshold d ∧ (finalState B p a d).r = d.r := by
  cases driveStats speed Reach.init (cap B d) with
  | intro k hk =>
    have h := hk.left
    rw [startSize l start] at h
    have lt := callCap (Nat.lt_of_lt_of_le pos (Nat.le_add_right B B)) d.n h (twoInitial d)
    refine ⟨?_,?_,hk.right.right.left⟩
    · unfold finalState
      rw [hk.right.left,start,List.length_nil,Nat.zero_add]
      exact lt
    · cases hk.right.right.right with
      | inl u => exact u
      | inr u => exact False.elim (Nat.ne_of_lt lt u)

def extract (last : Input) {n : Nat} (g : CNF n) : Option (Word n) :=
  match scan g last.r last.maps last.limit with
  | none => none
  | some j => some (restrict n (asBit (rebuild last.r last.maps j)))

def solve (B : Nat) (p : Rule) (a : Answers) (d : Input) (g : CNF d.n) :=
  extract (finalState B p a d) g

theorem solveSound (B : Nat) (p : Rule) (a : Answers) (d : Input) (g : CNF d.n)
    (w : Word d.n) (h : solve B p a d g = some w) : Sat g w := by
  unfold solve extract at h
  cases e : scan g (finalState B p a d).r (finalState B p a d).maps (finalState B p a d).limit with
  | none => rw [e] at h; cases h
  | some j =>
    rw [e] at h
    cases h
    exact (scanSound _ _ _ _ _ e).right

theorem solveComplete (l : Legal d g) (o : LayoutOK d) (start : d.maps = [])
    (speed : Fast B p a d) (safe : Safe p a d) (yes : Has g) :
    ∃ w, solve B p a d g = some w := by
  have h := driveTrace speed safe Reach.init (cap B d)
  cases (decideSource l o start h).mpr yes with
  | intro j hj =>
    unfold solve extract finalState
    rw [hj]
    exact ⟨_,rfl⟩

theorem boundedReduction (l : Legal d g) (o : LayoutOK d) (start : d.maps = [])
    (pos : 0 < B) (speed : Fast B p a d) (safe : Safe p a d) :
    (finalState B p a d).maps.length < cap B d ∧
    (finalState B p a d).limit < threshold d ∧
    ((∃ w, solve B p a d g = some w) ↔ Has g) := by
  have h := stopped l start pos speed
  refine ⟨h.left,h.right.left,?_,solveComplete l o start speed safe⟩
  intro found
  cases found with
  | intro w hw => exact ⟨w,solveSound _ _ _ _ _ _ hw⟩

#print axioms initialChain
#print axioms startSize
#print axioms twoInitial
#print axioms stopped
#print axioms solveSound
#print axioms solveComplete
#print axioms boundedReduction
end SatReview.Gen.Hist
