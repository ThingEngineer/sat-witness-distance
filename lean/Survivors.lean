import RankStep
namespace SatReview.Gen.Hist
open Names
inductive Chain (r : Nat) : List MapData → Nat → Nat → Prop where
  | start (n : Nat) : Chain r [] n n
  | push {ms : List MapData} {m : MapData} {n k l : Nat} :
      Step r m n k → Chain r ms k l → Chain r (m :: ms) n l

def rebuild (r : Nat) : List MapData → Nat → Nat
  | [], j => j
  | m :: ms, j => rebuild r ms (phi r m j)

-- Independent forward specification. Old ranks in a full block are
-- numbered by their position in the sorted list. Tail offsets are unchanged.
def forward (r : Nat) (m : MapData) (y j : Nat) :=
  (y < 2^r*m.q ∧ ∃ l, l < m.kept.length ∧ m.kept.getD l 0 = y%(2^r) ∧
    j = m.kept.length*(y/(2^r))+l) ∨
  (2^r*m.q ≤ y ∧ j = m.kept.length*m.q+(y-2^r*m.q))

def atRank (r : Nat) : List MapData → Nat → Nat → Nat → Prop
  | [], total, j, x => x < total ∧ j = x
  | m :: ms, total, j, x => ∃ y, atRank r ms total y x ∧ forward r m y j

def survivor (r : Nat) (ms : List MapData) (total x : Nat) :=
  ∃ j, atRank r ms total j x

variable {r n k l x y : Nat} {ms : List MapData}

theorem chainBound (h : Chain r ms n k) : n ≤ k := by
  induction h with
  | start => exact Nat.le_refl _
  | push u _ ih => exact Nat.le_trans (sizeOrder u) ih

theorem liftBound (h : Chain r ms n k) (hx : x < n) : rebuild r ms x < k := by
  induction h generalizing x with
  | start => exact hx
  | push u _ ih => exact ih (stepBound u hx)

theorem liftOrder (h : Chain r ms n k) (e : x < y) :
    rebuild r ms x < rebuild r ms y := by
  induction h generalizing x y with
  | start => exact e
  | push u _ ih => exact ih (stepOrder u.left e)

theorem liftInj (h : Chain r ms n k) (e : rebuild r ms x = rebuild r ms y) : x = y := by
  have le {i j : Nat} (p : rebuild r ms i = rebuild r ms j) : i ≤ j := by
    cases Nat.lt_or_ge j i with
    | inr g => exact g
    | inl g =>
      have bad := liftOrder h g
      rw [p] at bad
      exact False.elim (Nat.lt_irrefl _ bad)
  exact Nat.le_antisymm (le e) (le e.symm)

theorem forwardIff {m : MapData} (s : Step r m n k) (a b : Nat) :
    (a < k ∧ forward r m a b) ↔ (b < n ∧ phi r m b = a) := by
  cases s.right with
  | intro t et =>
    constructor
    · intro h
      have old := h.left
      rw [et.right.right] at old
      rw [et.right.left]
      cases h.right with
      | inl u =>
        cases u.right with
        | intro l e =>
          have q := earlyQuot (powPos r) u.left
          rw [e.right.right,fullValue s.left q e.left,e.right.left,Nat.add_comm (2^r*(a/2^r)),qrDecomp]
          exact ⟨Nat.lt_of_lt_of_le (Rank.blockLt q e.left) (Nat.le_add_right _ _),rfl⟩
      | inr u =>
        cases Nat.le.dest u.left with
        | intro d ed =>
          rw [← ed] at old
          rw [u.right,← ed,Rank.subtractPrefix,tailValue]
          exact ⟨Nat.add_lt_add_left (Rank.cancelLt old) _,rfl⟩
    · intro h
      rw [← h.right]
      refine ⟨stepBound s h.left,?_⟩
      cases Nat.lt_or_ge b (m.kept.length*m.q) with
      | inl lt =>
        cases Rank.splitFull b lt with
        | intro i hi =>
          cases hi with
          | intro l e =>
            rw [← e,fullValue s.left i.isLt l.isLt]
            have g := s.left.fit _ l.isLt
            have q := qrAt (powPos r) g (Eq.refl (2^r*i.val+m.kept.getD l.val 0))
            exact Or.inl ⟨Rank.blockLt i.isLt g,_,l.isLt,q.right,
              congrArg (fun z => m.kept.length*z+l.val) q.left⟩
      | inr ge =>
        cases Nat.le.dest ge with
        | intro l e =>
          rw [← e,tailValue]
          exact Or.inr ⟨Nat.le_add_right _ _,by rw [Rank.subtractPrefix]⟩

theorem atRankIff (h : Chain r ms n k) (j v : Nat) :
    atRank r ms k j v ↔ j < n ∧ rebuild r ms j = v := by
  induction h generalizing j with
  | start =>
    exact ⟨fun e => ⟨e.right.symm ▸ e.left,e.right⟩,
      fun e => ⟨(show j = v from e.right) ▸ e.left,e.right⟩⟩
  | @push ms m n k l s _ ih =>
    constructor
    · intro a
      cases a with
      | intro y hy =>
        have old := (ih y).mp hy.left
        have e := (forwardIff s y j).mp ⟨old.left,hy.right⟩
        exact ⟨e.left,(congrArg (rebuild r ms) e.right).trans old.right⟩
    · intro a
      have e := (forwardIff s (phi r m j) j).mpr ⟨a.left,rfl⟩
      exact ⟨_,(ih _).mpr ⟨e.left,a.right⟩,e.right⟩

theorem survivorIff (h : Chain r ms n k) (v : Nat) :
    survivor r ms k v ↔ ∃ j, j < n ∧ rebuild r ms j = v := by
  constructor
  · intro a
    cases a with
    | intro j e => exact ⟨j,(atRankIff h j v).mp e⟩
  · intro a
    cases a with
    | intro j e => exact ⟨j,(atRankIff h j v).mpr e⟩

theorem exactSurvivor (h : Chain r ms n k) (v : Nat) :
    survivor r ms k v ↔ ∃ j, j < n ∧ rebuild r ms j = v ∧
      ∀ t, t < n → rebuild r ms t = v → t = j := by
  constructor
  · intro ok
    cases (survivorIff h v).mp ok with
    | intro j e => exact ⟨j,e.left,e.right,fun _ _ u => liftInj h (u.trans e.right.symm)⟩
  · intro ok
    cases ok with
    | intro j e => exact (survivorIff h v).mpr ⟨j,e.left,e.right.left⟩
#print axioms chainBound
#print axioms liftBound
#print axioms liftOrder
#print axioms liftInj
#print axioms forwardIff
#print axioms atRankIff
#print axioms survivorIff
#print axioms exactSurvivor
end SatReview.Gen.Hist
