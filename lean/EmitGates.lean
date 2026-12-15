import ForgeFinal
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
-- One record per primitive operation. The four truth values of an
-- arbitrary binary gate are sampled in the wire encoding below.
inductive Gate where
  | alloc (x : Wire)
  | pin (x : Wire)
  | raw (x y z : Aux)
  | bridge (x : Wire) (z : Aux)
  | logic (f : Op2) (x y : Wire) (out : Nat)
  | maj (x y z : Aux) (out : Nat) (terminal : Bool)

abbrev Gates := List Gate
def rows : Gate → Rows
  | .alloc x => [⟨x,neg x,R⟩]
  | .pin x => (force x 0).rows
  | .raw x y z => (emitA x y z 0).rows
  | .bridge x z => (Gen.link x z 0).rows
  | .logic f x y i => (Gen.binary f x y i).rows
  | .maj x y z i t => (majority x y z t i).rows

def expand : Gates → Rows
  | [] => []
  | g::gs => rows g ++ expand gs

theorem nonempty (g : Gate) : 1 ≤ (rows g).length := by
  cases g with
  | alloc _ => exact Nat.le_refl _
  | raw _ _ _ => exact Nat.le_refl _
  | pin _ => exact (by decide : 1 ≤ 2)
  | bridge _ _ => exact (by decide : 1 ≤ 4)
  | logic _ _ _ _ => exact (by decide : 1 ≤ 5)
  | maj _ _ _ _ t =>
    cases t
    · exact (by decide : 1 ≤ 7)
    · exact (by decide : 1 ≤ 6)

theorem expandJoin (xs ys : Gates) : expand (xs++ys) = expand xs ++ expand ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,expand,expand,ih,Names.push]
#print axioms nonempty
#print axioms expandJoin
end SatReview.Gen.Hist.VM.Emit
