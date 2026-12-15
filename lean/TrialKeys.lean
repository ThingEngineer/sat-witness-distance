import StartReached
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
-- Low bit first. Each frame contains the binary key of a positive wire.
def pack : Bus → Bits → Bits
  | [], t => t
  | x::xs, t => packetWord (digitsOf x) (pack xs t)

def Fits (d : Nat) (x : Wire) := x.pos = true ∧ (digitsOf x).length ≤ d
def Ready (d : Nat) (xs : Bus) := ∀ x, x ∈ xs → Fits d x

theorem plainFits {i d : Nat} (h : K i ≤ d) : Fits d (plain i) :=
  ⟨rfl,keyShort h⟩
theorem raise {d : Nat} {x : Wire} (h : Fits d x) : Start.high x = x := by
  cases x with
  | mk a b c =>
    cases c
    · exact False.elim (Bool.noConfusion h.left)
    · rfl

theorem packedJoin (xs ys : Bus) (t : Bits) :
    pack (xs++ys) t = pack xs (pack ys t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,pack,ih,pack]
#print axioms plainFits
#print axioms raise
#print axioms packedJoin
end SatReview.Gen.Hist.VM.Trial
