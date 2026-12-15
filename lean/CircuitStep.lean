import CircuitPolar
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def step := Circuit.load ;; Circuit.select ;; Circuit.clear
def loop := each 7 Circuit.step
def ticks : Gate → Nat
  | .raw _ _ _ | .bridge _ _ | .maj _ _ _ _ _ => 1
  | _ => 0
def time : Gates → Nat
  | [] => 0
  | a::gs => ticks a + time gs
theorem fire {d : Nat} (es : Entries) (a : Args) (m : Mode) (g b : Bits) (r : Bank)
    (l : (Ledger.tape es).length ≤ d) (h : Emit.Fits a d) :
    Forge.Walk d 7 Circuit.step 1 (desk es (true::fields a (tag m g)) b r)
      (desk (act es a b m).fst g (act es a b m).snd r) :=
  once [[],[],[],[],[],[],Ledger.tape es] (fields a (tag m g)) (b::[]::[]::[]::r)
    ((Circuit.loadOk es a _ b r l h).next (Circuit.selectOk es a g b m r h))
theorem fireOk {d : Nat} (es : Entries) (a : Gate) (g b : Bits) (r : Bank)
    (l : (Ledger.tape es).length ≤ d) (h : (Forward.instruction a g).length ≤ d) :
    Forge.Walk d 7 Circuit.step (ticks a) (desk es (Forward.instruction a g) b r)
      (desk (Circuit.update es b a).fst g (Circuit.update es b a).snd r) := by
  cases a with
  | alloc => exact Forge.Walk.nil _ _ _ _
  | pin => exact Forge.Walk.nil _ _ _ _
  | logic => exact Forge.Walk.nil _ _ _ _
  | raw x y z =>
    exact fire es (args (.raw x y z)) .row g b r l
      (Emit.fieldsFit _ _ (Nat.le_of_succ_le h)).left
  | bridge x z =>
    have u := fire es (args (.bridge x z)) .digit g b r l
      (Emit.fieldsFit _ _ (Nat.le_of_succ_le h)).left
    have e : Circuit.read es R = Circuit.value es R := by
      show (Circuit.value es R == true) = Circuit.value es R
      cases Circuit.value es R <;> rfl
    have eq : Circuit.read es (args (.bridge x z)).a = Circuit.value es R := e
    unfold act at u
    rw [eq] at u
    exact u
  | maj x y z j t =>
    exact fire es (args (.maj x y z j t)) .vote g b r l
      (Emit.fieldsFit _ _ (Nat.le_of_succ_le h)).left
#print axioms fire
#print axioms fireOk
end SatReview.Gen.Hist.VM.Circuit
