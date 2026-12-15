import MachineTransfer
namespace SatReview.Gen.Hist.VM
open Names
variable {P : Listing} {p j e z o : Nat} {v : Bool}

theorem put0 (h : At P p (.put 0 v j)) (x : Bits) (r : Bank) :
    Route P ⟨p,x::r⟩ 1 ⟨j,(v::x)::r⟩ := Route.one (Step.put [] x r h)

theorem put1 (h : At P p (.put 1 v j)) (x y : Bits) (r : Bank) :
    Route P ⟨p,x::y::r⟩ 1 ⟨j,x::(v::y)::r⟩ := Route.one (Step.put [x] y r h)

theorem put2 (h : At P p (.put 2 v j)) (x y z : Bits) (r : Bank) :
    Route P ⟨p,x::y::z::r⟩ 1 ⟨j,x::y::(v::z)::r⟩ :=
  Route.one (Step.put [x,y] z r h)

theorem take0 (h : At P p (.take 0 e z o)) (x : Bits) (r : Bank) :
    Route P ⟨p,x::r⟩ 1 ⟨popNext x e z o,x.drop 1::r⟩ :=
  Route.one (Step.take [] x r h)

theorem take1 (h : At P p (.take 1 e z o)) (x y : Bits) (r : Bank) :
    Route P ⟨p,x::y::r⟩ 1 ⟨popNext y e z o,x::y.drop 1::r⟩ :=
  Route.one (Step.take [x] y r h)

theorem take2 (h : At P p (.take 2 e z o)) (x y t : Bits) (r : Bank) :
    Route P ⟨p,x::y::t::r⟩ 1 ⟨popNext t e z o,x::y::t.drop 1::r⟩ :=
  Route.one (Step.take [x,y] t r h)

def Placed (P : Listing) (p : Nat) (u : Listing) :=
  ∀ i op, At u i op → At P (p+i) op

theorem placed (P : Listing) : Placed P 0 P := by
  intro i op h
  rw [Nat.zero_add]
  exact h

theorem placedParts {a b : Listing} (h : Placed P p (a++b)) :
    Placed P p a ∧ Placed P (p+a.length) b := by
  constructor
  · intro i op u
    apply h
    clear h
    induction a generalizing i with
    | nil => cases i <;> cases u
    | cons v vs ih =>
      cases i with
      | zero => exact u
      | succ i => exact ih i u
  · intro i op u
    rw [Nat.add_assoc]
    apply h
    clear h
    induction a with
    | nil => rw [List.length_nil,Nat.zero_add]; exact u
    | cons v vs ih => rw [List.length_cons,Nat.succ_add]; exact ih
#print axioms put0
#print axioms put1
#print axioms put2
#print axioms take0
#print axioms take1
#print axioms take2
#print axioms placed
#print axioms placedParts
end SatReview.Gen.Hist.VM
