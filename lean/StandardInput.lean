import ResizeExact
namespace SatReview.Gen.Hist.VM.Standard
open Names Iso Aff TapeTM Measure Resize
-- false supplies the formula, true prefixes the requested length in unary.
def input (pair : Bool) {n : Nat} (g : CNF n) :=
  if pair then unary n (putCNF g []) else putCNF g []
def fixedLength (m : TapeTM.Machine) :=
  ∀ j x, ((tape m (unary j x)).reply []).length = j
def total (m : TapeTM.Machine) :=
  ∀ j x, Exact j (tape m (unary j x))
def problem (pair : Bool) (m : TapeTM.Machine) {n : Nat} (g : CNF n) :=
  tape m (Standard.input pair g)
def send (pair : Bool) (p : Program) :=
  TapeTM.translate (Resize.program p (if pair then 0 else 1))
def receive (pair : Bool) (m : TapeTM.Machine) :=
  Resize.program (TMCall.machineOut m) (if pair then 2 else 1)

theorem sized (pair : Bool) (p : Program) : Standard.total (Standard.send pair p) := by
  intro j x
  let i := if pair then 0 else 1
  exact exactLength (combine (Resize.law p i j x) (exportVM (Resize.program p i) (unary j x)))

theorem asTape (p : Program) (i j : Nat) (x : Bits) :
    Resize.Aligned j (Measure.machine p (repeatHeader j x i))
      (tape (TapeTM.translate (Resize.program p i)) (unary j x)) :=
  combine (Resize.law p i j x) (exportVM (Resize.program p i) (unary j x))

theorem forward (pair : Bool) (p : Program) {n : Nat} (g : CNF n) :
    Resize.Aligned n (Measure.machine p (putCNF g [])) (problem pair (Standard.send pair p) g) := by
  unfold problem Standard.send Standard.input
  cases pair with
  | false =>
    rw [if_neg (by decide),if_neg (by decide)]
    unfold putCNF
    exact asTape p 1 n _
  | true =>
    rw [if_pos rfl,if_pos rfl]
    exact asTape p 0 n _

theorem backward (pair : Bool) (m : TapeTM.Machine) {n : Nat} (g : CNF n) :
    Resize.Aligned n (problem pair m g) (Measure.machine (receive pair m) (putCNF g [])) := by
  have e := alter (exportTM m (Standard.input pair g)) (Resize.fit n)
  cases pair with
  | false => exact combine e (Resize.law (TMCall.machineOut m) 1 n (SelfReduce.body g))
  | true => exact combine e (Resize.law (TMCall.machineOut m) 2 n (SelfReduce.body g))
#print axioms sized
#print axioms asTape
#print axioms forward
#print axioms backward
end SatReview.Gen.Hist.VM.Standard
