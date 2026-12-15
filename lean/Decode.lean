import GlobalScope
namespace SatReview.Gen.Names
def findTag : Bus → Nat → Bool
  | [], _ => false
  | x :: xs, n => if x.id = n then x.plain else findTag xs n

def encoded (d : Input) (a : Env) := restrict (owners d).length (lifted a (owners d))

-- Use the first matching owner for its flag. Values on unused names
-- have no effect on any declared coordinate.
def decode (d : Input) (v : Word (owners d).length) : Env := fun n =>
  unpackBits (owners d) (extend _ v) (2*n + bit (findTag (owners d) n))

theorem getTag {u : Env} {m : Nat} {xs : Bus} (h : InScope (tagged u) m xs)
    (j : Nat) (lt : j < xs.length) :
    let x := xs.getD j R
    x.id < m ∧ u x.id = x.plain := by
  induction xs generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ lt)
  | cons x xs ih =>
    cases j with
    | zero => exact h.left
    | succ j => exact ih h.right j (Nat.lt_of_succ_lt_succ lt)

theorem consistent (d : Input) (i j : Fin (owners d).length)
    (e : ((owners d).getD i.val R).id = ((owners d).getD j.val R).id) :
    ((owners d).getD i.val R).plain = ((owners d).getD j.val R).plain := by
  cases globalLayout d with
  | intro u h =>
    exact (getTag h.names i.val i.isLt).right.symm.trans
      ((congrArg u e).trans (getTag h.names j.val j.isLt).right)

theorem ownerRange (d : Input) (i : Fin (owners d).length) :
    ((owners d).getD i.val R).id < (record d).next := by
  cases globalLayout d with
  | intro _ h => exact (getTag h.names i.val i.isLt).left

theorem tagFound {u : Env} {m : Nat} {xs : Bus} (h : InScope (tagged u) m xs)
    (j : Nat) (lt : j < xs.length) :
    findTag xs (xs.getD j R).id = u (xs.getD j R).id := by
  induction xs generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ lt)
  | cons x xs ih =>
    have tagX : u x.id = x.plain := h.left.right
    rw [findTag]
    cases j with
    | zero => exact (if_pos (Eq.refl x.id)).trans tagX.symm
    | succ j =>
      cases decEq x.id (xs.getD j R).id with
      | isTrue e => exact (if_pos e).trans (tagX.symm.trans (congrArg u e))
      | isFalse e => exact (if_neg e).trans (ih h.right j (Nat.lt_of_succ_lt_succ lt))

theorem roundTrip (d : Input) (v : Word (owners d).length) (h : Sat (formula d) v)
    (i : Fin (owners d).length) : encoded d (decode d v) i = v i := by
  have z := reconstruct (owners d) (extend _ v) ((allCyclesExact _ _).mp
    ((concatSat _ _ _).mp h).right) i
  have e : extend _ v i.val = v i := by
    unfold extend
    rw [dif_pos i.isLt]
  cases globalLayout d with
  | intro u l =>
    let x := (owners d).getD i.val R
    have f : findTag (owners d) x.id = x.plain :=
      (tagFound l.names _ i.isLt).trans (getTag l.names _ i.isLt).right
    have a : decode d v x.id = unpackBits (owners d) (extend _ v) (key x) := by
      unfold decode
      rw [f]
      rfl
    exact a.trans (z.trans e)

theorem encodeIff (d : Input) (a : Env) :
    Sat (formula d) (encoded d a) ↔ valid a (record d).rows :=
  Iff.trans (finiteSat (formula d) (lifted a (owners d))) (namedLift d a)

theorem sameWord (d : Input) (v : Word (owners d).length) (a : Env)
    (e : ∀ i, encoded d a i = v i) :
    Sat (formula d) v ↔ valid a (record d).rows := by
  have t (j : Nat) (hj : j < (owners d).length) : lifted a (owners d) j = extend _ v j := by
    unfold extend
    rw [dif_pos hj]
    exact e ⟨j,hj⟩
  exact Iff.trans (Iff.intro
    (onlyDeclared (formula d) (extend _ v) (lifted a (owners d)) (fun j hj => (t j hj).symm))
    (onlyDeclared (formula d) _ _ t)) (namedLift d a)

theorem decodeValid (d : Input) (v : Word (owners d).length) (h : Sat (formula d) v) :
    valid (decode d v) (record d).rows :=
  (sameWord d v _ (roundTrip d v h)).mp h

theorem bareIff (d : Input) (v : Word (owners d).length) :
    Sat (formula d) v ↔ ∃ a, valid a (record d).rows ∧ ∀ i, encoded d a i = v i := by
  constructor
  · intro h
    exact ⟨decode d v,decodeValid d v h,roundTrip d v h⟩
  · intro h
    cases h with
    | intro a ha => exact (sameWord d v a ha.right).mpr ha.left

theorem bareHas (d : Input) : Has (formula d) ↔ ∃ a, valid a (record d).rows := by
  constructor
  · intro h
    cases h with
    | intro v hv => exact ⟨decode d v,decodeValid d v hv⟩
  · intro h
    cases h with
    | intro a ha => exact ⟨encoded d a,(encodeIff d a).mpr ha⟩

theorem bareUnique (d : Input) : Unique (formula d) ↔
    ∃ a, valid a (record d).rows ∧ ∀ b, valid b (record d).rows →
      ∀ i, encoded d a i = encoded d b i := by
  constructor
  · intro h
    cases h with
    | intro v hv =>
      exact ⟨decode d v,decodeValid d v hv.left,fun b hb i =>
        (roundTrip d v hv.left i).trans (hv.right (encoded d b) ((encodeIff d b).mpr hb) i)⟩
  · intro h
    cases h with
    | intro a ha =>
      refine ⟨encoded d a,(encodeIff d a).mpr ha.left,?_⟩
      intro v hv i
      exact (ha.right _ (decodeValid d v hv) i).trans (roundTrip d v hv i)
#print axioms getTag
#print axioms consistent
#print axioms ownerRange
#print axioms tagFound
#print axioms roundTrip
#print axioms encodeIff
#print axioms sameWord
#print axioms decodeValid
#print axioms bareIff
#print axioms bareHas
#print axioms bareUnique
end SatReview.Gen.Names
