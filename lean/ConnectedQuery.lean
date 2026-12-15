import Twins
namespace SatReview.Gen.Hist
open Names
def hasContacts (q : Input) := ∀ i, ownerKey (owners q) i ≠ 0 →
  ∃ r, r ∈ (record q).rows ∧ contact (ownerKey (owners q) i) r

theorem alignAll (xs : Bus) : aligned (ownerKey xs) 0 xs := by
  intro i h
  unfold ownerKey
  exact congrArg (fun j => key (xs.getD j R)) (Nat.zero_add i)

theorem connectedQuery (q : Input) (t : ∀ c, c ∈ formula q → Triple c)
    (a : hasContacts q) (d : Option (Fin (owners q).length)) : Connected (formula q) d := by
  apply fromVariables t
  intro P z i j pi pj
  have s : shaped d P (formula q) := ⟨t,z⟩
  have e := sameOwner (owners q) (s.sub (fun c h => (onEither c _ _).mpr (Or.inr h)))
  have u := alignAll (owners q)
  have g : ∀ v, ownerKey (owners q) v ≠ 0 → grounded (ownerKey (owners q)) d P (ownerKey (owners q) v) := by
    intro v ne
    exact rowGround (tail := spares (record q).value) (rs := (record q).rows) u
      (h := fit (record q).rows (record q).value)
      (s.sub (fun c h => (onEither c _ _).mpr (Or.inl h))) (a v ne)
  exact (viaGround e g i j pi pj).mp

theorem incidenceBoth (q : Input) (t : ∀ c, c ∈ formula q → Triple c)
    (a : hasContacts q) : Connected (formula q) none ∧
    ∀ i, Connected (formula q) (some i) :=
  ⟨connectedQuery q t a none, fun i => connectedQuery q t a (some i)⟩
#print axioms alignAll
#print axioms connectedQuery
#print axioms incidenceBoth
end SatReview.Gen.Hist
