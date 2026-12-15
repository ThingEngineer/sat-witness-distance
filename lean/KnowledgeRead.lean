import KnowledgeWrites
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
def correct (a : Env) (xs : Gates) := valid a (Emit.expand xs)
theorem split (a : Env) (xs ys : Gates) :
    correct a (xs++ys) ↔ correct a xs ∧ correct a ys := by
  unfold correct
  rw [expandJoin]
  exact joinValid _ _ _
theorem single {g : Gate} (h : correct a [g]) : valid a (Emit.rows g) :=
  ((joinValid a (Emit.rows g) []).mp h).left
theorem read (x : Aux) (h : Known a es x.id) :
    Circuit.read es (liftA x) = av a x := by
  have t : Circuit.value es (liftA x) = a x.id := h false
  rw [Circuit.read,t]
  rfl
theorem digitOk (a : Env) (c i j : Nat) (es : Table) (t : Bits)
    (u : Low a c es) (h : correct a (Signal.pair i j)) :
    Circuit.evaluate (Signal.pair i j) es (a j::t) = (assign a es i,t) := by
  have v : correct a [.bridge (Gen.plain j) (aux i)] :=
    ((split a [.alloc (liftA (aux i))] [.bridge (Gen.plain j) (aux i)]).mp h).right
  have p := (linkTruth a (Gen.plain j) (aux i) 0).mp (single v)
  have z : av a root = a 0 := auxRead _ _
  rw [auxRead,z,readPlain] at p
  have e : Circuit.value es R = a 0 := u.root false
  have f : Circuit.bridge (Circuit.value es R) (a j::t) = a i := by
    rw [e]
    exact p.symm
  exact congrArg (fun y => (Circuit.write (keyAt i) y es,t)) f
theorem snoc (n : Nat) (a : Env) (t : Bits) :
    serialize (n+1) a ++ t = serialize n a ++ (a n::t) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (a 0)) (ih (fun j => a (j+1)))
#print axioms split
#print axioms single
#print axioms read
#print axioms digitOk
#print axioms snoc
end SatReview.Gen.Hist.VM.Knowledge
