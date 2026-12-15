import TapeTMRisk
namespace SatReview.Gen.Hist.VM.Emulate
open Names Iso Aff Selector Schedule Query Forge TapeTM
def bits : TapeTM.Cells → Bits
  | [] => []
  | none::s => false::bits s
  | some v::s => true::v::bits s
def write (p i : Nat) (c : Symbol) (j : Nat) : Listing :=
  match c with
  | none => [.put i false j,.halt false]
  | some v => [.put i v (p+1),.put i true j]
def read (p i a e z o : Nat) : Listing :=
  [.take i a e (p+1),.take i z z o]
def go (a e z o : Nat) : TapeTM.Cells → Nat
  | [] => a
  | none::_ => e
  | some false::_ => z
  | some true::_ => o

variable {P : Listing} {p i j a e z o : Nat} {F : Bits → Bank}
theorem width (p i : Nat) (c : Symbol) (j : Nat) : (Emulate.write p i c j).length = 2 := by
  cases c <;> rfl

theorem put (h : Port i F) (c : Symbol) (s : TapeTM.Cells) (l : Placed P p (Emulate.write p i c j)) :
    Route P ⟨p,F (bits s)⟩ 2 ⟨j,F (bits (c::s))⟩ := by
  cases c with
  | none => exact (putPort (l 0 _ rfl) h (bits s)).weaken (by decide : 1 ≤ 2)
  | some v => exact (putPort (l 0 _ rfl) h (bits s)).join (putPort (l 1 _ rfl) h _)

theorem get (h : Port i F) (s : TapeTM.Cells) (l : Placed P p (Emulate.read p i a e z o)) :
    Route P ⟨p,F (bits s)⟩ 2 ⟨go a e z o s,F (bits (rest s))⟩ := by
  have u : At P p (.take i a e (p+1)) := l 0 _ rfl
  have v : At P (p+1) (.take i z z o) := l 1 _ rfl
  cases s with
  | nil => exact (popPort u h []).weaken (by decide : 1 ≤ 2)
  | cons c s =>
    cases c with
    | none => exact (popPort u h (false::bits s)).weaken (by decide : 1 ≤ 2)
    | some w =>
      have k := (popPort u h (true::w::bits s)).join (popPort v h (w::bits s))
      cases w <;> exact k
#print axioms width
#print axioms put
#print axioms get
end SatReview.Gen.Hist.VM.Emulate
