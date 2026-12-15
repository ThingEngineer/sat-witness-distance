import AffineRequest
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def val : Bits → Nat
  | [] => 0
  | v::vs => bit v + 2*val vs

def tidy : Bits → Prop
  | [] => True
  | v::vs => tidy vs ∧ (vs = [] → v = true)

def finalBit (c : Bool) : Bits := if c then [true] else []

def extra : Bits → Bool → Bits
  | [],c => finalBit c
  | y::ys,c => sumBit false y c :: extra ys (carry false y c)

def added : Bits → Bits → Bool → Bits
  | [],b,c => extra b c
  | x::xs,[],c => sumBit x false c :: added xs [] (carry x false c)
  | x::xs,y::ys,c => sumBit x y c :: added xs ys (carry x y c)

theorem pairedInduct {motive : Bits → Bits → Prop} (a b : Bits)
    (empty : motive [] [])
    (left : ∀ x xs, motive xs [] → motive (x::xs) [])
    (right : ∀ y ys, motive [] ys → motive [] (y::ys))
    (both : ∀ x xs y ys, motive xs ys → motive (x::xs) (y::ys)) : motive a b := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => exact empty
    | cons y ys ih => exact right y ys ih
  | cons x xs ih =>
    cases b with
    | nil => exact left x xs (ih [])
    | cons y ys => exact both x xs y ys (ih ys)

theorem merge (x y c : Bool) (u v : Nat) :
    bit (sumBit x y c) + 2*(u+v+bit (carry x y c)) =
    (bit x+2*u)+(bit y+2*v)+bit c := by
  rw [Nat.add_comm (u+v),Nat.mul_add,← Nat.add_assoc,fullAdder,Nat.mul_add]
  rw [Nat.add_right_comm (bit x+bit y) (bit c),Nat.add_assoc (bit x) (bit y),
    Nat.add_left_comm (bit y) (2*u),← Nat.add_assoc (bit x)]

theorem valCons (v : Bool) (x : Bits) : val (v::x) = bit v+2*val x := rfl

theorem addedVal (a b : Bits) (c : Bool) : val (added a b c) = val a + val b + bit c := by
  induction a,b using pairedInduct generalizing c with
  | empty => cases c <;> rfl
  | left x xs ih =>
    rw [added,valCons,ih]
    exact merge x false c (val xs) 0
  | right y ys ih =>
    have e : added [] (y::ys) c = sumBit false y c :: added [] ys (carry false y c) := rfl
    rw [e,valCons,ih]
    exact merge false y c 0 (val ys)
  | both x xs y ys ih =>
    rw [added,valCons,ih]
    exact merge x y c (val xs) (val ys)
#print axioms pairedInduct
#print axioms merge
#print axioms valCons
#print axioms addedVal
end SatReview.Gen.Hist.VM.Selector
