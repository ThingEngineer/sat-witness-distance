import CookComplete
namespace SatReview.Gen.Hist.VM.SelfReduce
open Names Iso
variable {n : Nat}
def pin (g : CNF n) (i : Fin n) (v : Bool) : CNF n := [⟨i,v⟩]::g
def unit (j : Nat) (v : Bool) (s : Bits) := true::true::unary j (v::false::s)
def body (g : CNF n) := putList (putList putLit) g []

theorem encoded (g : CNF n) (i : Fin n) (v : Bool) :
    body (pin g i v) = unit i.val v (body g) := rfl

theorem width (g : CNF n) (i : Fin n) (v : Bool) (h : Width g) :
    Width (pin g i v) := by
  intro c e
  cases e with
  | head => exact (by decide : 1 ≤ 3)
  | tail _ l => exact h _ l

theorem agree (g : CNF n) (i : Fin n) (v : Bool) (a : Nat → Bool) :
    Accept (pin g i v) a ↔ a i.val = v ∧ Accept g a := by
  have e (x y z : Bool) :
      (((x == y) || false) && z) = true ↔ x = y ∧ z = true := by
    cases x <;> cases y <;> cases z <;> decide
  exact e (a i.val) v (eval a g)

theorem choose (g : CNF n) (i : Fin n) (h : Has g) (v : Bool)
    (a : v = true ↔ Has (pin g i true)) : Has (pin g i v) := by
  cases v with
  | true => exact a.mp rfl
  | false =>
    cases h with
    | intro w e =>
      refine ⟨w,(agree _ _ _ _).mpr ⟨?_,e⟩⟩
      cases u : SatReview.extend n w i.val with
      | false => rfl
      | true => exact (a.mpr ⟨w,(agree _ _ _ _).mpr ⟨u,e⟩⟩).symm
#print axioms encoded
#print axioms width
#print axioms agree
#print axioms choose
end SatReview.Gen.Hist.VM.SelfReduce
