import Coverage
namespace SatReview.Gen

def coherent (xs : Bus) (v : Env) :=
  ∀ i j : Fin xs.length, ownerKey xs i = ownerKey xs j → v i.val = v j.val

theorem allCyclesExact (xs : Bus) (v : Env) :
    Accept (allCycles xs) v ↔ coherent xs v := by
  apply Iff.trans (eachGroup v (buckets xs))
  apply Iff.trans (arrayAll v (groupArray xs))
  constructor
  · intro h i j e
    exact h _ i ((bucketExact xs _ i).mpr e) j ((bucketExact xs _ j).mpr rfl)
  · intro h k i hi j hj
    exact h i j (((bucketExact xs k i).mp hi).trans ((bucketExact xs k j).mp hj).symm)

def unpackBits (xs : Bus) (v : Env) : Env := fun k =>
  match bucket (groupArray xs) k with
  | [] => false
  | i :: _ => v i.val

def keyed (a : Env) (xs : Bus) : Env := fun i => a (key (xs.getD i R))

theorem reconstruct (xs : Bus) (v : Env) (ok : coherent xs v) (i : Fin xs.length) :
    keyed (unpackBits xs v) xs i.val = v i.val := by
  have p : i ∈ bucket (groupArray xs) (ownerKey xs i) := (bucketExact xs _ i).mpr rfl
  have eq : keyed (unpackBits xs v) xs i.val = unpackBits xs v (ownerKey xs i) := rfl
  rw [eq]
  unfold unpackBits
  cases u : bucket (groupArray xs) (ownerKey xs i) with
  | nil => rw [u] at p; cases p
  | cons j js =>
    apply ok j i
    apply (bucketExact xs _ j).mp
    rw [u]
    exact List.Mem.head _

theorem canonicalCycles (a : Env) (xs : Bus) : Accept (allCycles xs) (keyed a xs) := by
  apply (allCyclesExact xs _).mpr
  intro i j e
  exact congrArg a e

theorem keyId (x y : Wire) (e : key x = key y) : x.id = y.id := by
  have hb (b : Bool) : bit b < 2 := by cases b <;> decide
  have u (p q : Wire) (ep : key p = key q) : p.id ≤ q.id := by
    cases Nat.lt_or_ge q.id p.id with
    | inr h => exact h
    | inl h =>
      have hq : key q < 2*p.id := Rank.blockLt h (hb q.plain)
      rw [← ep] at hq
      exact False.elim (Nat.not_le_of_gt hq (Nat.le_add_right _ _))
  exact Nat.le_antisymm (u x y e) (u y x e.symm)

theorem namedLift (d : Input) (a : Env) :
    Accept (formula d) (lifted a (owners d)) ↔ valid a (record d).rows := by
  have h : Accept (allCycles (owners d)) (lifted a (owners d)) := by
    apply (allCyclesExact _ _).mpr
    intro i j e
    exact congrArg a (keyId _ _ e)
  unfold formula
  apply Iff.trans (concatSat _ _ _)
  exact ⟨fun p => (externalExact d a).mp p.left,fun p => ⟨(externalExact d a).mpr p,h⟩⟩

-- Rename signals to their full allocation key. This does not assume
-- a global freshness theorem identifying bare names and owner keys.
def tag (x : Wire) : Wire := ⟨key x,x.plain,x.pos⟩
def tagRow (c : Row) : Row := ⟨tag c.x,tag c.y,tag c.z⟩
def keyedValid (d : Input) (a : Env) := valid a ((record d).rows.map tagRow)

theorem tagLength (rs : Rows) : (rs.map tagRow).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons _ cs ih => exact congrArg Nat.succ ih

theorem tagExternal (n : Nat) (rs : Rows) (j : Nat)
    (h : j+6*rs.length ≤ n) (hm : j+6*(rs.map tagRow).length ≤ n) :
    external n (rs.map tagRow) j hm = external n rs j h := by
  induction rs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    have s : j+6+6*cs.length ≤ n := by
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 6,← Nat.add_assoc] at h
      exact h
    have t : j+6+6*(cs.map tagRow).length ≤ n := by rw [tagLength]; exact s
    have e : external n (tagRow c :: cs.map tagRow) j hm = external n (c :: cs) j h := by
      rw [external,external]
      dsimp
      rw [ih (j+6) s t]
      rfl
    exact e

theorem tagSlots (rs : Rows) (tail : Bus) :
    slots (rs.map tagRow) (tail.map tag) = (slots rs tail).map tag := by
  induction rs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map,slots,ih,slots]
    rfl

theorem keyMap (xs : Bus) (i : Nat) :
    (xs.map tag).getD i R = tag (xs.getD i R) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem physicalLift (d : Input) (a : Env) :
    Accept (formula d) (keyed a (owners d)) ↔ keyedValid d a := by
  unfold formula
  apply Iff.trans (concatSat _ _ _)
  have h : 0+6*(record d).rows.length ≤ (owners d).length := fit (record d).rows (record d).value
  have hm : 0+6*((record d).rows.map tagRow).length ≤ (owners d).length := by
    rw [tagLength]
    exact h
  rw [← tagExternal _ _ _ h hm]
  have q := projection a (keyed a (owners d)) _ ((spares (record d).value).map tag) 0 hm (by
    intro k
    rw [Nat.zero_add,tagSlots]
    unfold lifted
    rw [keyMap]
    rfl)
  exact ⟨fun p => q.mp p.left,fun p => ⟨q.mpr p,canonicalCycles a _⟩⟩

theorem physicalIff (d : Input) (v : Env) :
    Accept (formula d) v ↔ ∃ a, keyedValid d a ∧
      ∀ i : Fin (owners d).length, keyed a (owners d) i.val = v i.val := by
  constructor
  · intro h
    have recov := reconstruct (owners d) v ((allCyclesExact _ _).mp
      ((concatSat _ _ _).mp h).right)
    refine ⟨unpackBits (owners d) v, (physicalLift d _).mp ?_,recov⟩
    exact onlyDeclared _ v _ (fun i hi => (recov ⟨i,hi⟩).symm) h
  · intro h
    cases h with
    | intro a p =>
      exact onlyDeclared _ _ v (fun i hi => p.right ⟨i,hi⟩) ((physicalLift d a).mpr p.left)

#print axioms allCyclesExact
#print axioms reconstruct
#print axioms canonicalCycles
#print axioms keyId
#print axioms namedLift
#print axioms tagLength
#print axioms tagExternal
#print axioms tagSlots
#print axioms keyMap
#print axioms physicalLift
#print axioms physicalIff
end SatReview.Gen

