import AffineRows
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- The scanner strips a unary declaration if present. An all-ones source
-- has an empty body. This total convention makes no validity assertion.
def tailBody : Bits → Bits
  | [] => []
  | false::x => x
  | true::x => tailBody x

def assembled (x a : Bits) (rows : Nat) :=
  let n := leading x
  let acc := rowsOut n rows a (unaryOut (vars n rows) [])
  rev acc (tailBody x)

theorem stripUnary (n : Nat) (t : Bits) : tailBody (unary n t) = t := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem tailShort (x : Bits) : (tailBody x).length ≤ x.length := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons b x ih =>
    cases b with
    | false => exact Nat.le_succ _
    | true => exact Nat.le_trans ih (Nat.le_succ _)

theorem assembledExact {n : Nat} (g : CNF n) (j : Nat) (a : Bits) :
    assembled (putCNF g []) a j = putCNF (encode g j a) [] := by
  have e : leading (putCNF g []) = n := leadingUnary n _
  have f : tailBody (putCNF g []) = body g [] := stripUnary n _
  unfold assembled
  dsimp only
  rw [e,f,rowsReverse,unaryReverse]
  rfl
#print axioms stripUnary
#print axioms tailShort
#print axioms assembledExact
end SatReview.Gen.Hist.VM.Aff
