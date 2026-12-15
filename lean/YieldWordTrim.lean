import YieldWordPack
namespace SatReview.Gen.Hist.VM.YieldWord
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def trim := Flow.join YieldWord.read (Flow.join Shape (Flow.join clip Pack))
def pad (r : Bank) := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def out (w : Bits) (r : Bank) := w::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem trimOk {n k : Nat} (g : CNF n) (a : Option (Word k)) (r : Bank) :
    Executes trim (Harvest.output (SearchRanks.word a) (putCNF g []::pad r))
      (out ((raw a).take n) r) := by
  let y := putCNF g []
  let w := raw a
  have t := readOk a ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::pad r)
  have j := ShapeOk w y (pad r)
  have u := clipOk w y ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::pad r)
  have l : leading y = n := leadingUnary _ _
  rw [l] at u
  exact Flow.link t (Flow.link j (Flow.link u (PackOk (w.take n) y ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::pad r))))
open SatReview.Gen.Hist.VM.Steady
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n)

theorem trimmed : ((raw (padded P m g)).take n) = raw (classRecover P.s P.L P.b g m) := by
  unfold padded classRecover
  cases e : classSolve P.s P.L P.b g m with
  | none =>
    have h (j : Nat) : ([] : Bits).take j = [] := by cases j <;> rfl
    exact h n
  | some v => exact trimSerial v (enoughPad n _)
#print axioms trimOk
#print axioms trimmed
end SatReview.Gen.Hist.VM.YieldWord
