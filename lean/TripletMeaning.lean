import TripletOuter
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Clean (p : Nat → Prop) (xs : List Nat) (f : Bool) := f = true ∧ ∀ x, x ∈ xs → p x
theorem extend {p : Nat → Prop} {xs : List Nat} {x : Nat} {u f : Bool}
    (h : u = true ↔ f = true ∧ p x) :
    Clean p xs u ↔ Clean p (x::xs) f := by
  constructor
  · intro b
    have a := h.mp b.left
    refine ⟨a.left,?_⟩
    intro y hy
    cases hy with
    | head => exact a.right
    | tail _ t => exact b.right y t
  · intro b
    exact ⟨h.mpr ⟨b.left,b.right _ (.head _)⟩,fun y hy => b.right y (.tail _ hy)⟩
theorem empty (p : Nat → Prop) (f : Bool) : f = true ↔ Clean p [] f :=
  ⟨fun e => ⟨e,fun _ h => by cases h⟩,fun e => e.left⟩
theorem flagOk (f : Bool) (t z : Nat) : flag f t z = true ↔ f = true ∧ t ≠ z := by
  cases decEq t z with
  | isTrue h =>
    rw [flag,if_pos h]
    exact ⟨fun e => (by cases e),fun e => False.elim (e.right h)⟩
  | isFalse h =>
    rw [flag,if_neg h]
    exact ⟨fun e => ⟨e,h⟩,fun e => e.left⟩
theorem cleanC (k t a b : Nat) (xs : List Nat) (f : Bool) :
    scanC k t a b xs f = true ↔ Clean (fun c => t ≠ Triplet.sum k a b c) xs f := by
  induction xs generalizing f with
  | nil => exact empty _ _
  | cons x xs ih => exact Iff.trans (ih _) (extend (flagOk _ _ _))
theorem cleanB (k t a : Nat) (cs xs : List Nat) (f : Bool) :
    scanB k t a cs xs f = true ↔
      Clean (fun b => ∀ c, c ∈ cs → t ≠ Triplet.sum k a b c) xs f := by
  induction xs generalizing f with
  | nil => exact empty _ _
  | cons x xs ih => exact Iff.trans (ih _) (extend (cleanC _ _ _ _ _ _))
theorem cleanA (k t : Nat) (cs xs : List Nat) (f : Bool) :
    scanA k t cs xs f = true ↔
      Clean (fun a => ∀ b, b ∈ cs → ∀ c, c ∈ cs → t ≠ Triplet.sum k a b c) xs f := by
  induction xs generalizing f with
  | nil => exact empty _ _
  | cons x xs ih => exact Iff.trans (ih _) (extend (cleanB _ _ _ _ _ _))
#print axioms extend
#print axioms empty
#print axioms flagOk
#print axioms cleanC
#print axioms cleanB
#print axioms cleanA
end SatReview.Gen.Hist.VM.Triplet
