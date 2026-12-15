import TrialCommit
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def sumAt (a : Job) (w : Nat) :=
  plus a.z w a.xs (number a.z w a.v) a.sub a.i
def muxAt (a : Job) (w : Nat) :=
  let u := sumAt a w
  Gen.choose a.z w u.value.snd u.value.fst a.xs u.next
def traceAt (a : Job) (w : Nat) :=
  let u := sumAt a w
  (plusLog a.z w a.xs (number a.z w a.v) a.sub a.i).gates ++
    ((chooseLog a.z w u.value.snd u.value.fst a.xs u.next).gates ++ [])

theorem projections (a : Job) {w : Nat} (l : a.w = w) :
    a.pick.circuit.next = (muxAt a w).next ∧
    a.pick.circuit.value = (muxAt a w).value ∧
    a.circuit.value.snd = (sumAt a w).value.snd ∧
    a.emitted = traceAt a w := by
  cases l
  have b := a.chooseBridge (Eq.refl a.w)
  refine ⟨b.left,b.right.left,rfl,?_⟩
  rw [Job.emitted,b.right.right,traceAt]
  dsimp only
  rw [nilEnd]
  rfl

def divLog (p : Constants) (w b : Nat) (rev : Bus) (j : Nat) (qr : Bus × Bus) :
    Logged (divStep p w b rev j qr) := by
  unfold divStep
  apply resetLog
  exact seqLog (plusLog _ _ _ _ _) (fun _ => seqLog (chooseLog _ _ _ _ _) (fun _ => unitLog _))
#print axioms projections
end SatReview.Gen.Hist.VM.Trial
