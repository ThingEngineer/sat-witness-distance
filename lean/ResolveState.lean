import ResolveFormula
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {d n : Nat}
structure Safe (a : Request n) (d : Nat) : Prop where
  room : Room d n a.xs
  width : Width a.f
  zero : short d a.p.zero
  pos : a.p.zero.pos = true
  one : Trial.Fits d a.p.one
  budget : K (a.i+3*a.f.length) ≤ d
  count : a.f.length ≤ d

variable {a : Request n}
theorem below (h : Safe a d) {k : Nat} (l : k ≤ a.f.length) :
    K (part a k).next ≤ d := by
  rw [fresh]
  exact Nat.le_trans (kMono (Nat.add_le_add_left (Nat.mul_le_mul_left 3 l) _)) h.budget

theorem accumulator (h : Safe a d) {k : Nat} (l : k ≤ a.f.length) :
    Trial.Fits d (part a k).value := by
  cases k with
  | zero => exact h.one
  | succ k =>
    have v := below h l
    rw [(partStep a k).left] at v
    rw [(partStep a k).right]
    exact plainFits (Start.earlier v)

theorem suffix (f : CNF n) (k : Nat) (l : k < f.length) :
    f.drop k = f.getD k []::f.drop (k+1) ∧ f.getD k [] ∈ f := by
  induction k generalizing f with
  | zero =>
    cases f with
    | nil => cases l
    | cons _ _ => exact ⟨rfl,.head _⟩
  | succ k ih =>
    cases f with
    | nil => cases l
    | cons _ xs =>
      have u := ih xs (Nat.le_of_succ_le_succ l)
      exact ⟨u.left,.tail _ u.right⟩

def panel (a : Request n) (g : Bits) (k : Nat) :=
  buffer (tape (logPart a k) g) (valKey (part a k).next) (digitsOf (part a k).value)
    (digitsOf a.p.zero) (Splice.buf a.xs) [] []

def state (a : Request n) (g : Bits) (k : Nat) (r : Bank) :=
  panel a g k ++ (putList (putList putLit) (a.f.drop k) []::[]::[]::r)
#print axioms below
#print axioms accumulator
#print axioms suffix
end SatReview.Gen.Hist.VM.Resolve
