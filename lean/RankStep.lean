import ScoreError
namespace SatReview.Gen.Hist
open Names
-- Sizes are oriented backwards, from the current population to its predecessor.
structure Table (r : Nat) (m : MapData) : Prop where
  pos : 0 < m.kept.length
  size : m.kept.length ≤ 2^r
  fit : ∀ k, k < m.kept.length → m.kept.getD k 0 < 2^r
  sorted : ∀ k l, k < l → l < m.kept.length → m.kept.getD k 0 < m.kept.getD l 0

def Step (r : Nat) (m : MapData) (now old : Nat) :=
  Table r m ∧ ∃ t, t < 2^r ∧ now = m.kept.length*m.q+t ∧ old = 2^r*m.q+t

def phi (r : Nat) (m : MapData) (j : Nat) :=
  let b := m.kept.length
  if j < b*m.q then 2^r*(j/b)+m.kept.getD (j%b) 0
  else 2^r*m.q+(j-b*m.q)

-- Direct test on an OLD rank. All tail positions bypass the table.
def keptOld (r : Nat) (m : MapData) (x : Nat) :=
  2^r*m.q ≤ x ∨ ∃ l, l < m.kept.length ∧ m.kept.getD l 0 = x%(2^r)

variable {r w now old j k : Nat} {m : MapData}

theorem powPos (n : Nat) : 0 < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem qrUnique {b i l q t : Nat} (hl : l < b) (ht : t < b)
    (e : b*i+l = b*q+t) : i = q ∧ l = t := by
  have le {a c u v : Nat} (h : v < b) (eq : b*a+u = b*c+v) : a ≤ c := by
    cases Nat.lt_or_ge c a with
    | inr p => exact p
    | inl p =>
      have lt := Rank.blockLt p h
      rw [← eq] at lt
      exact False.elim (Nat.not_le_of_gt lt (Nat.le_add_right _ _))
  have f := Nat.le_antisymm (le ht e) (le hl e.symm)
  rw [f] at e
  exact ⟨f,Rank.cancelEq e⟩

theorem qrAt {b i l x : Nat} (hb : 0 < b) (hl : l < b) (e : b*i+l = x) :
    i = x/b ∧ l = x%b := by
  apply qrUnique hl (Nat.mod_lt x hb)
  rw [e,Nat.add_comm,qrDecomp]

theorem earlyQuot {b q x : Nat} (hb : 0 < b) (h : x < b*q) : x/b < q := by
  cases Rank.splitFull x h with
  | intro a ha =>
    cases ha with
    | intro l eq =>
      rw [← (qrAt hb l.isLt eq).left]
      exact a.isLt

theorem sizeOrder (s : Step r m now old) : now ≤ old := by
  cases s.right with
  | intro t h =>
    rw [h.right.left,h.right.right]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ s.left.size) _

theorem fullValue (s : Table r m) {i l : Nat} (hi : i < m.q) (hl : l < m.kept.length) :
    phi r m (m.kept.length*i+l) = 2^r*i + m.kept.getD l 0 := by
  have e := qrAt s.pos hl (Eq.refl (m.kept.length*i+l))
  unfold phi
  rw [if_pos (Rank.blockLt hi hl),← e.left,← e.right]

theorem tailValue (r : Nat) (m : MapData) (l : Nat) :
    phi r m (m.kept.length*m.q+l) = 2^r*m.q+l := by
  unfold phi
  rw [if_neg (fun h => Nat.not_le_of_gt h (Nat.le_add_right _ _)),Rank.subtractPrefix]

theorem fullBound (s : Table r m) (h : j < m.kept.length*m.q) :
    phi r m j < 2^r*m.q := by
  unfold phi
  rw [if_pos h]
  exact Rank.blockLt (earlyQuot s.pos h) (s.fit _ (Nat.mod_lt _ s.pos))

theorem stepBound (s : Step r m now old) (h : j < now) : phi r m j < old := by
  cases s.right with
  | intro t a =>
    rw [a.right.left] at h
    rw [a.right.right]
    cases Nat.lt_or_ge j (m.kept.length*m.q) with
    | inl lt => exact Nat.lt_of_lt_of_le (fullBound s.left lt) (Nat.le_add_right _ _)
    | inr ge =>
      cases Nat.le.dest ge with
      | intro l e =>
        rw [← e] at h
        rw [← e,tailValue]
        exact Nat.add_lt_add_left (Rank.cancelLt h) _

theorem stepKept (s : Table r m) (j : Nat) : keptOld r m (phi r m j) := by
  unfold phi
  cases Nat.lt_or_ge j (m.kept.length*m.q) with
  | inl lt =>
    rw [if_pos lt]
    have h := Nat.mod_lt j s.pos
    exact Or.inr ⟨_,h,(qrAt (powPos r) (s.fit _ h)
      (Eq.refl (2^r*(j/m.kept.length)+m.kept.getD (j%m.kept.length) 0))).right⟩
  | inr ge =>
    rw [if_neg (fun e => Nat.not_le_of_gt e ge)]
    exact Or.inl (Nat.le_add_right _ _)

theorem stepOnto (s : Step r m now old) (h : k < old) (a : keptOld r m k) :
    ∃ j, j < now ∧ phi r m j = k := by
  cases s.right with
  | intro t b =>
    rw [b.right.left]
    rw [b.right.right] at h
    cases Nat.lt_or_ge k (2^r*m.q) with
    | inr ge =>
      cases Nat.le.dest ge with
      | intro l e =>
        rw [← e] at h
        exact ⟨_,Nat.add_lt_add_left (Rank.cancelLt h) _,(tailValue _ _ _).trans e⟩
    | inl lt =>
      cases a with
      | inl ge => exact False.elim (Nat.not_le_of_gt lt ge)
      | inr ok =>
        cases ok with
        | intro l hl =>
          have hi := earlyQuot (powPos r) lt
          refine ⟨_,Nat.lt_of_lt_of_le (Rank.blockLt hi hl.left) (Nat.le_add_right _ _),?_⟩
          rw [fullValue s.left hi hl.left,hl.right,Nat.add_comm,qrDecomp]

theorem stepOrder (s : Table r m) (h : j < k) : phi r m j < phi r m k := by
  let b := m.kept.length
  cases Nat.lt_or_ge k (b*m.q) with
  | inl lt =>
    have hj := Nat.mod_lt j s.pos
    have hk := Nat.mod_lt k s.pos
    have e (x : Nat) : b*(x/b)+x%b = x := by rw [Nat.add_comm,qrDecomp]
    have jl : j/b ≤ k/b := by
      cases Nat.lt_or_ge (k/b) (j/b) with
      | inr ge => exact ge
      | inl l =>
        have u := Rank.blockLt l hk
        rw [e k] at u
        exact False.elim (Nat.not_le_of_gt (Nat.lt_trans h u)
          (Nat.le.intro (e j)))
    unfold phi
    rw [if_pos lt,if_pos (Nat.lt_trans h lt)]
    cases Nat.lt_or_ge (j/b) (k/b) with
    | inl l => exact Nat.lt_of_lt_of_le (Rank.blockLt l (s.fit _ hj)) (Nat.le_add_right _ _)
    | inr ge =>
      have eq : j/m.kept.length = k/m.kept.length := Nat.le_antisymm jl ge
      have z : b*(j/b)+j%b < b*(k/b)+k%b := by rw [e,e]; exact h
      rw [show j/b = k/b from eq] at z
      rw [eq]
      exact Nat.add_lt_add_left (s.sorted _ _ (Rank.cancelLt z) hk) _
  | inr ge =>
    cases Nat.le.dest ge with
    | intro l el =>
      rw [← el,tailValue]
      cases Nat.lt_or_ge j (b*m.q) with
      | inl lt => exact Nat.lt_of_lt_of_le (fullBound s lt) (Nat.le_add_right _ _)
      | inr gej =>
        cases Nat.le.dest gej with
        | intro d ed =>
          rw [← el,← ed] at h
          rw [← ed,tailValue]
          exact Nat.add_lt_add_left (Rank.cancelLt h) _
#print axioms powPos
#print axioms qrUnique
#print axioms qrAt
#print axioms earlyQuot
#print axioms sizeOrder
#print axioms fullValue
#print axioms tailValue
#print axioms fullBound
#print axioms stepBound
#print axioms stepKept
#print axioms stepOnto
#print axioms stepOrder
end SatReview.Gen.Hist
