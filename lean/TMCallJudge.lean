import TMCallClock
namespace SatReview.Gen.Hist.VM.TMCall
open Names Iso Aff Selector Schedule Query Forge TapeTM
def ports : Ports := ⟨19,fun b => if b then 20 else 19⟩
def judge (c : TapeTM.Table) := TMCall.code c [.halt false,.halt true] TMCall.ports
theorem halt {c : TapeTM.Table} {s : Config} {v : Bool × Bits} (h : Emulate.Ended TMCall.ports [[]] v s) :
    Solves (judge c) s 1 0 (fun _ => v.fst) := by
  have z : At (judge c) 19 (.halt false) := rfl
  have o : At (judge c) 20 (.halt true) := rfl
  cases h with
  | fault _ _ _ _ _ => exact Solves.halt z (fun _ _ => rfl)
  | halt b _ _ _ _ _ =>
    cases b with
    | false => exact Solves.halt z (fun _ _ => rfl)
    | true => exact Solves.halt o (fun _ _ => rfl)

def bill (c : Clock) := (TMCall.price c).add (Budget.fixed 1)
theorem decide (m : TapeTM.Machine) (x b : Bits) (l : b.length = m.clock.bound x.length) :
    Solves (judge m.table) (drawn 0 x b [[],[],[]]) ((bill m.clock).clock.bound x.length) 0
      (fun _ => (TapeTM.result m x b).fst) := by
  cases TMCall.execute m.table [.halt false,.halt true] TMCall.ports x b with
  | intro s v =>
    rw [l] at v
    exact (Solves.lead v.left (TMCall.halt (c:=m.table) v.right)).weaken
      ((bill m.clock).covers _)

def normal (m : TapeTM.Machine) := VM.counter m.clock ++ (judge m.table).map (relocate (VM.counter m.clock).length)
def normalPrice (c : Clock) := (counterBudget c).add (clockBudget (bill c).clock)

theorem normalRun (m : TapeTM.Machine) (x : Bits) :
    Solves (normal m) (initial 5 x) ((normalPrice m.clock).clock.bound x.length) 0
      (fun _ => (TapeTM.result m x []).fst) := by
  have h := placedParts (placed (normal m))
  have v := h.right
  rw [Nat.zero_add] at v
  have w := TMCall.decide m x _ (tallyLen _)
  unfold TapeTM.result at w
  rw [defaultBits] at w
  have z := shiftSolves (p:=(VM.counter m.clock).length) v w
  exact (Solves.lead (counterRun m.clock h.left x [[],[]]) z).weaken ((normalPrice m.clock).covers _)
#print axioms halt
#print axioms decide
#print axioms normalRun
end SatReview.Gen.Hist.VM.TMCall
