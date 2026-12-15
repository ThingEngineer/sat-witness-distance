import TrialLoop
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
namespace Job
variable (a : Job)
theorem reconstruction (j : Nat) (l : j ≤ a.w) :
    List.reverseAux (a.xs.drop j) (a.saved j) = a.xs.reverse := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have b := ih (Nat.le_of_succ_le l)
    rw [(nextFrame a.xs j a.z.zero l).left] at b
    exact b

theorem restored : a.saved a.w = a.xs.reverse := by
  have t := a.reconstruction a.w (Nat.le_refl _)
  unfold w at t
  rw [consumed] at t
  exact t

def circuit := plus a.z a.w a.xs a.rhs a.sub a.i
def records := (plusLog a.z a.w a.xs a.rhs a.sub a.i).gates
theorem recordEq : a.records = a.logAt a.w := nilEnd _
theorem wordEq : a.circuit.value.fst = (a.D a.w).reverse := rfl
theorem wireEq : a.circuit.value.snd = a.C a.w := rfl
theorem indexEq : a.circuit.next = a.keyAt a.w := a.keyEq _

def entry (g : Bits) := cells a.e a.i a.init.snd g (Forge.binary a.v) []
  (pack a.xs []) [] ++ [markers a.w [false]]
def finish (g : Bits) := cells a.e a.circuit.next a.circuit.value.snd
  (tape a.records g) (remaining a.v a.w) (pack (a.D a.w) []) [] (pack a.xs.reverse [])

theorem exactWord {d : Nat} (h : a.Room d) (g : Bits) (r : Bank) :
    Good d (each 14 (oneDigit a.sub)) (a.entry g ++ r) (a.finish g ++ ([]::r)) := by
  have t := Forge.Walk.exit (a.state a.w g) [] r
    (h.loop a.w (Nat.le_refl _) g [false] r) h.width
  have spent : a.xs.drop a.w = [] := consumed _
  have b : a.finish g = a.state a.w g := by
    rw [finish,recordEq,indexEq,wireEq,state,restored,spent,pack]
  rw [b]
  exact t
end Job
#print axioms Job.reconstruction
#print axioms Job.restored
#print axioms Job.recordEq
#print axioms Job.wordEq
#print axioms Job.wireEq
#print axioms Job.indexEq
#print axioms Job.exactWord
end SatReview.Gen.Hist.VM.Trial
