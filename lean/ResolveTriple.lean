import ResolveSecond
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {d n : Nat} {xs : Bus}
def first (xs : Bus) (z : Wire) (cl : Clause n) := resolve xs z z cl
def second (xs : Bus) (z : Wire) (cl : Clause n) :=
  resolve xs z (first xs z cl) (cl.drop 1)
def third (xs : Bus) (z : Wire) (cl : Clause n) :=
  resolve xs z (second xs z cl) ((cl.drop 1).drop 1)
def scan := Init ;; next ;; First ;; next ;; Second ;; next ;; eat 8
def readIn (g i c : Bits) (z : Wire) (xs : Bus) (s : Bits) (r : Bank) :=
  buffer g i c (digitsOf z) (Splice.buf xs) [] [] ++ (s::[]::[]::r)
def loaded (g i c : Bits) (z : Wire) (xs : Bus) (s : Bits) (a b e : Wire) (r : Bank) :=
  buffer g i c (digitsOf z) (Splice.buf xs) [] (wrap e) ++ (s::wrap a::wrap b::r)
theorem shortAll (h : Room d n xs) (z : Wire) (cl : Clause n) (b : short d z) :
    short d (first xs z cl) ∧ short d (second xs z cl) ∧ short d (third xs z cl) := by
  have x := nextSize h z z cl b
  have y := nextSize h z _ (cl.drop 1) x
  exact ⟨x,y,nextSize h z _ ((cl.drop 1).drop 1) y⟩

theorem three (cl : Clause n) (l : cl.length ≤ 3) :
    ((cl.drop 1).drop 1).drop 1 = [] := by
  cases cl with
  | nil => rfl
  | cons _ u =>
    cases u with
    | nil => rfl
    | cons _ v =>
      cases v with
      | nil => rfl
      | cons _ w =>
        cases w with
        | nil => rfl
        | cons _ _ => exact False.elim (Nat.not_lt_zero _
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ l))))
#print axioms shortAll
#print axioms three
end SatReview.Gen.Hist.VM.Resolve
