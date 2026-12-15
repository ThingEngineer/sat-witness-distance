import CycleBridge
namespace SatReview.Gen

-- Pointwise agreement is required only on keys that have physical
-- positions. Values assigned to unused function arguments are immaterial.
def agreeOnKeys (d : Input) (a b : Env) :=
  ∀ i : Fin (owners d).length, a (ownerKey (owners d) i) = b (ownerKey (owners d) i)

theorem physicalSat (d : Input) (v : Word (owners d).length) :
    Sat (formula d) v ↔ ∃ a, keyedValid d a ∧
      ∀ i : Fin (owners d).length, a (ownerKey (owners d) i) = v i := by
  have t := physicalIff d (extend _ v)
  have e (i : Fin (owners d).length) : extend _ v i.val = v i := by
    unfold extend
    rw [dif_pos i.isLt]
  constructor
  · intro h
    cases t.mp h with
    | intro a ha => exact ⟨a,ha.left,fun i => (ha.right i).trans (e i)⟩
  · intro h
    cases h with
    | intro a ha => exact t.mpr ⟨a,ha.left,fun i => (ha.right i).trans (e i).symm⟩

def wordFor (d : Input) (a : Env) : Word (owners d).length :=
  fun i => a (ownerKey (owners d) i)

theorem liftSat (d : Input) (a : Env) (h : keyedValid d a) :
    Sat (formula d) (wordFor d a) := (physicalSat d _).mpr ⟨a,h,fun _ => rfl⟩

theorem hasIff (d : Input) : Has (formula d) ↔ ∃ a, keyedValid d a := by
  constructor
  · intro h
    cases h with
    | intro v hv =>
      cases (physicalSat d v).mp hv with
      | intro a ha => exact ⟨a,ha.left⟩
  · intro h
    cases h with
    | intro a ha => exact ⟨wordFor d a,liftSat d a ha⟩

theorem uniqueIff (d : Input) : Unique (formula d) ↔
    ∃ a, keyedValid d a ∧ ∀ b, keyedValid d b → agreeOnKeys d a b := by
  constructor
  · intro h
    cases h with
    | intro v hv =>
      cases (physicalSat d v).mp hv.left with
      | intro a ha =>
        exact ⟨a,ha.left,fun b hb i => (ha.right i).trans
          (hv.right (wordFor d b) (liftSat d b hb) i)⟩
  · intro h
    cases h with
    | intro a ha =>
      refine ⟨wordFor d a,liftSat d a ha.left,?_⟩
      intro v hv i
      cases (physicalSat d v).mp hv with
      | intro b hb => exact (ha.right b hb.left i).trans (hb.right i)

#print axioms physicalSat
#print axioms liftSat
#print axioms hasIff
#print axioms uniqueIff
end SatReview.Gen

