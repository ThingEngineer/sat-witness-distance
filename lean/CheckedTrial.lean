import RecoveryLength
namespace SatReview.Gen.Hist.Iso
open Names
variable {n k : Nat} {q : Chance} {m : Program}
def checked (g : CNF n) : Option (Word k) → Option (Word n)
  | none => none
  | some v => if eval (extend k v) g then some (trimWord n v) else none

theorem checkedSound (g : CNF n) (u : Option (Word k)) (v : Word n)
    (h : checked g u = some v) : Sat g v := by
  cases u with
  | none => cases h
  | some w =>
    rw [checked] at h
    dsimp only at h
    cases decEq (eval (extend k w) g) true with
    | isTrue e =>
      rw [if_pos e] at h
      cases h
      exact (finiteSat g _).mpr e
    | isFalse e => rw [if_neg e] at h; cases h

theorem keepProjection {g : CNF n} {j : Nat} {a : Bits} {w : Word (vars n j)}
    (h : Sat (encode g j a) w) : checked g (some w) = some (trimWord n w) := by
  have e : eval (extend _ w) g = true := ((encodeFiber g j a).sound _ h).left
  rw [checked]
  dsimp only
  rw [if_pos e]

def recoverOn (q : Chance) (m : Program) (g : CNF n) (j : Nat) (a b : Bits) :=
  checked g (Walsh.uniformWitness q m (vars n j) (encode g j a) b)

def found (u : Option (Word n)) := bit u.isSome
def wins (t : Nat) (r : Bits → Option (Word n)) := coinTotal t (fun b => found (r b))

def trusted (q : Chance) (m : Program) := ∀ n (g : CNF n),
  (∀ b v, Walsh.uniformWitness q m n g b = some v → Sat g v) ∧
  (Width g → Unique g → AtLeast 15 16 (Walsh.uniformCoins q m n g)
    (fun b => ∃ v, Walsh.uniformWitness q m n g b = some v))

theorem foundIff (u : Option (Word n)) : u.isSome = true ↔ ∃ v, u = some v := by
  cases u with
  | none =>
    constructor
    · intro h; cases h
    · intro h; cases h with | intro _ e => cases e
  | some v => exact ⟨fun _ => ⟨v,rfl⟩,fun _ => rfl⟩

theorem recoverLaw (ok : trusted q m) (g : CNF n) (j : Nat) (a b : Bits) :
    (recoverOn q m g j a b).isSome = true ↔
    ∃ v, Walsh.uniformWitness q m (vars n j) (encode g j a) b = some v := by
  unfold recoverOn
  cases e : Walsh.uniformWitness q m (vars n j) (encode g j a) b with
  | none =>
    constructor
    · intro h; cases h
    · intro h; cases h with | intro _ u => cases u
  | some w =>
    rw [keepProjection ((ok _ _).left b w e)]
    exact ⟨fun _ => ⟨w,rfl⟩,fun _ => rfl⟩
#print axioms checkedSound
#print axioms keepProjection
#print axioms foundIff
#print axioms recoverLaw
end SatReview.Gen.Hist.Iso
