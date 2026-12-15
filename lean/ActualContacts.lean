import RootCompile
namespace SatReview.Gen.Hist
open Names
variable {q : Input}
def labelCount (q : Input) (j : Nat) := (bucket (groupArray (owners q)) j).length

theorem lowerCount (q : Input) (k : Nat) :
    bill (byKey k) (record q).rows ≤ labelCount q k := by
  rw [labelCount,keyedLength,owners,weighSlots]
  exact Nat.le_add_right _ _

theorem keyOfSeed (i : Fin (owners q).length) (w : Wire)
    (e : w.id = ((owners q).getD i.val R).id)
    (b : 4 ≤ bill (byKey (key w)) (record q).rows) :
    ownerKey (owners q) i = key w := by
  have h := Nat.le_trans b (lowerCount q (key w))
  have pos : 0 < labelCount q (key w) := Nat.lt_of_lt_of_le (by decide) h
  have u : ∃ j, j ∈ bucket (groupArray (owners q)) (key w) := by
    unfold labelCount at pos
    cases l : bucket (groupArray (owners q)) (key w) with
    | nil => rw [l] at pos; exact False.elim (Nat.not_lt_zero _ pos)
    | cons j js => exact ⟨j,List.Mem.head _⟩
  cases u with
  | intro j hj =>
    have v := (bucketExact _ _ _).mp hj
    have a := e.symm.trans (keyId _ w v).symm
    have t := consistent q i j a
    exact Eq.trans (show ownerKey (owners q) i = ownerKey (owners q) j from by
      unfold ownerKey key
      rw [a,t]) v

theorem contactCount (q : Input) (i : Fin (owners q).length)
    (nz : ownerKey (owners q) i ≠ 0) :
    4 ≤ labelCount q (ownerKey (owners q) i) ∧
      ∃ r, r ∈ (record q).rows ∧ contact (ownerKey (owners q) i) r := by
  cases globalLayout q with
  | intro u h =>
    have a := getTag h.names i.val i.isLt
    let v := (owners q).getD i.val R
    have p : 1 ≤ v.id := by
      cases Nat.eq_zero_or_pos v.id with
      | inr l => exact l
      | inl l =>
        have t : v.plain = false := a.right.symm.trans ((congrArg u l).trans h.rootTag)
        have z : key v = 0 := by rw [key,l,t]; rfl
        exact False.elim (nz z)
    cases rootCompile q 1 v.id p a.left with
    | intro w f =>
      have e := keyOfSeed (q := q) i w f.left f.right.left
      rw [e]
      exact ⟨Nat.le_trans f.right.left (lowerCount q _),f.right.right⟩

theorem physicalContacts (q : Input) : hasContacts q :=
  fun i nz => (contactCount q i nz).right

theorem fourEach (q : Input) (i : Fin (owners q).length) :
    4 ≤ labelCount q (ownerKey (owners q) i) := by
  cases decEq (ownerKey (owners q) i) 0 with
  | isTrue e => rw [e]; exact Nat.le_trans (anchorFour q) (lowerCount q _)
  | isFalse e => exact (contactCount q i e).left

theorem actualIncidence (q : Input) (t : ∀ c, c ∈ formula q → Triple c) :
    ∀ d, Connected (formula q) d := connectedQuery q t (physicalContacts q)
#print axioms lowerCount
#print axioms keyOfSeed
#print axioms contactCount
#print axioms physicalContacts
#print axioms fourEach
#print axioms actualIncidence
end SatReview.Gen.Hist
