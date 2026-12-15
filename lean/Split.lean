import Gates
namespace SatReview.Emit
variable {n : Nat}

-- Each list index is a fresh physical variable. The payload gives its
-- logical label and occurrence polarity. Internal clauses reuse positions.
def positions : CNF n → List (Lit n)
  | [] => []
  | c :: cs => c ++ (c ++ positions cs)

def selected (m : Mask n) : List (Lit n) → Nat
  | [] => 0
  | l :: ls => bit (m l.idx) + selected m ls

theorem selectedAppend (m : Mask n) (c d : List (Lit n)) :
    selected m (c ++ d) = selected m c + selected m d := by
  induction c with
  | nil => rw [selected, Nat.zero_add]; rfl
  | cons l ls ih => rw [List.cons_append,selected,selected,ih,Nat.add_assoc]

theorem pairAdd (a b : Nat) : a+b+(a+b) = (a+a)+(b+b) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b, Nat.add_comm b a, Nat.add_assoc,
      Nat.add_assoc]

theorem twice (m : Mask n) (c : Clause n) :
    selected m c + selected m c = copies m c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    rw [selected,copies,pairAdd,ih]
    cases m l.idx <;> rfl

theorem physicalCharge (m : Mask n) (g : CNF n) :
    selected m (positions g) = charge m g := by
  induction g with
  | nil => rfl
  | cons c cs ih =>
    rw [positions,selectedAppend,selectedAppend,← Nat.add_assoc,twice,ih,charge]

theorem lenAppend (c d : Clause n) :
    (c ++ d).length = c.length + d.length := by
  induction c with
  | nil => exact (Nat.zero_add d.length).symm
  | cons l ls ih =>
    rw [List.cons_append,List.length_cons,ih,List.length_cons,Nat.succ_add]

theorem sixPerTriple (g : CNF n) (h : ∀ c, c ∈ g → c.length = 3) :
    (positions g).length = 6*g.length := by
  induction g with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (List.Mem.head _)
    have hs := ih (fun d hd => h d (List.Mem.tail _ hd))
    rw [positions,lenAppend,lenAppend,hc,hs,List.length_cons,
        Nat.mul_succ,← Nat.add_assoc,Nat.add_comm 6]

-- The wraparound implication closes a chain. Every bit then agrees
-- with the starting bit. The third variable in cycleEval is arbitrary.
def chain (x : Bool) : List Bool → Bool → Prop
  | [], y => (!x || y) = true
  | b :: bs, y => (!x || b) = true ∧ chain b bs y

theorem chainForward (x y : Bool) (bs : List Bool) (h : chain x bs y) :
    x = true → y = true := by
  induction bs generalizing x with
  | nil =>
    rw [chain] at h
    intro hx
    rw [hx] at h
    exact h
  | cons b bs ih =>
    rw [chain] at h
    intro hx
    apply ih b h.right
    have step := h.left
    rw [hx] at step
    exact step

theorem cycleEquality (x : Bool) (bs : List Bool) (h : chain x bs x) :
    ∀ b, b ∈ bs → b = x := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons a bs ih =>
    rw [chain] at h
    have eq : a = x := by
      have f := chainForward a x bs h.right
      have s := h.left
      revert f s
      cases a <;> cases x <;> decide
    cases eq
    intro b hb
    cases hb with
    | head => rfl
    | tail _ ht => exact ih h.right b ht

#print axioms selectedAppend
#print axioms pairAdd
#print axioms twice
#print axioms physicalCharge
#print axioms lenAppend
#print axioms sixPerTriple
#print axioms chainForward
#print axioms cycleEquality
end SatReview.Emit
