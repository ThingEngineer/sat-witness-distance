import DividerInvariant
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def zeros (e : Nat) : Nat → Bus
  | 0 => []
  | w+1 => plain (e+1)::zeros e w

theorem constantZero (e w : Nat) : number (consts e) w 0 = zeros e w := by
  have bitOff (j : Nat) : 0 >>> j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (fun v => v / 2) ih
  have headEq (j : Nat) : constWire (consts e) 0 j = plain (e+1) := by
    rw [constWire,digit,bitOff]
    rfl
  have allZero (xs : List Nat) :
      xs.map (constWire (consts e) 0) = zeros e xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map,headEq,ih,List.length_cons,zeros]
  have hl : (List.range w).length = w := by
    have aux (k : Nat) (l : List Nat) :
        (List.range.loop k l).length = k+l.length := by
      induction k generalizing l with
      | zero => exact (Nat.zero_add _).symm
      | succ k ih => rw [List.range.loop,ih,List.length_cons,Nat.succ_add,Nat.add_succ]
    exact aux w []
  exact (allZero (List.range w)).trans (congrArg (zeros e) hl)

theorem zerosReady {d e : Nat} (he : K (e+2) ≤ d) (w : Nat) :
    Trial.Ready d (zeros e w) := by
  induction w with
  | zero => exact emptyReady _
  | succ _ ih => exact readyCons (plainFits (Start.earlier he)) ih
#print axioms constantZero
#print axioms zerosReady
end SatReview.Gen.Hist.VM.Divider
