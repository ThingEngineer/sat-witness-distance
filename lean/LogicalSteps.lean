import MachineLink
namespace SatReview.Gen.Hist.VM
open Names
structure Config where
  pc : Nat
  data : Bank

def physical (k : Nat) (P : Listing) (s : Config) := base (address k P s.pc) s.data
def size (s : Config) := distance s.data
def rate (d : Nat) := d+2+d

inductive Step (P : Listing) : Config → Config → Prop where
  | put {p j : Nat} {b : Bool} (xs : Bank) (x : Bits) (ys : Bank)
      (h : At P p (.put xs.length b j)) :
      Step P ⟨p,xs++(x::ys)⟩ ⟨j,xs++((b::x)::ys)⟩
  | take {p e z o : Nat} (xs : Bank) (x : Bits) (ys : Bank)
      (h : At P p (.take xs.length e z o)) :
      Step P ⟨p,xs++(x::ys)⟩ ⟨popNext x e z o,xs++(x.drop 1::ys)⟩

variable {P : Listing} {s u : Config}

theorem costPrefix (a b : Bank) : distance a ≤ distance (a++b) := by
  induction a with
  | nil =>
    cases b with
    | nil => exact Nat.le_refl _
    | cons x t =>
      have h : 2 ≤ 1+(4*x.length+1) := Nat.add_le_add_left (Nat.le_add_left 1 _) 1
      exact Nat.le_trans h (Nat.le_add_right _ _)
  | cons x _ ih => exact Nat.add_le_add_left ih _

theorem raiseCost {x y : Bits} (a b : Bank) (h : y.length ≤ x.length+1) :
    distance (a++(y::b)) ≤ distance (a++(x::b))+4 := by
  induction a with
  | nil =>
    have l := Nat.mul_le_mul_left 4 h
    rw [Nat.mul_succ] at l
    have t := Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right l 1) 1) (distance b)
    rw [Nat.add_right_comm (4*x.length) 4,← Nat.add_assoc 1 (_+1),Nat.add_right_comm _ 4] at t
    exact t
  | cons z a ih =>
    have t := Nat.add_le_add_left ih (1+(4*z.length+1))
    rw [← Nat.add_assoc] at t
    exact t

theorem growth (s1 : Step P s u) : size u ≤ size s + 4 := by
  cases s1 with
  | put a _ b _ => exact raiseCost a b (Nat.le_refl _)
  | take a x b _ =>
    apply raiseCost a b
    cases x with
    | nil => decide
    | cons => exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)

theorem oneStep (k : Nat) (h : Step P s u) :
    ∃ d, d ≤ rate (size s) ∧ Path (compile k P) (physical k P s) d (physical k P u) := by
  cases h with
  | put xs x ys h =>
    have a := costPrefix xs (x::ys)
    exact ⟨_,Nat.add_le_add (Nat.add_le_add_right a 2) a,writePath (linked k h) rfl x ys⟩
  | take xs x ys h =>
    have a := costPrefix xs (x::ys)
    have z := readPath (xs:=xs) (linked k h) rfl x ys
    cases x with
    | nil => exact ⟨_,Nat.add_le_add (Nat.add_le_add_right a 2) a,z⟩
    | cons v _ => cases v <;> exact ⟨_,Nat.add_le_add (Nat.add_le_add_right a 2) a,z⟩
#print axioms costPrefix
#print axioms raiseCost
#print axioms growth
#print axioms oneStep
end SatReview.Gen.Hist.VM
