import TMCallResult
namespace SatReview.Gen.Hist.VM.TMCall
open Names Iso Aff Selector Schedule Query Forge TapeTM
open Iso.Budget
def price (c : Clock) : Budget (fun n => TMCall.fee n (c.bound n)) :=
  let s := timesK 2 Budget.size
  let t := timesK 2 (clockBudget c)
  let a := (((s.add s).add t).add t).add (s.add (timesK 3 Budget.size))
  a.add (timesK 9 (clockBudget c))

def full (c : Clock) : Budget (fun n => fullTime n (c.bound n)) :=
  let z := Budget.fixed 0
  let u := (Budget.size.add (z.add ((clockBudget c).add z))).add (TMCall.price c)
  (TMCall.price c).add ((u.add (Budget.fixed 1)).add ((timesK 3 u).add (timesK 2 u)))

theorem client (m : TapeTM.Machine) (x : Bits) :
    OutputLaw.Client m.clock (full m.clock).clock (TMCall.emit m.table) 2 x
      (fun b => (TapeTM.result m x b).snd) := by
  intro b e
  cases outputRun m.table x b with
  | intro r w =>
    rw [e] at w
    exact ⟨r,w.grow ((full m.clock).covers _)⟩

theorem defaultBits (c : TapeTM.Table) (n : Nat) (s : Snapshot) :
    TapeTM.compute c n s (tally n) = TapeTM.compute c n s [] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [TapeTM.compute,TapeTM.compute]
    cases c.get? s.pc with
    | none => rfl
    | some a =>
      cases a with
      | halt _ => rfl
      | toss z o => exact ih _
      | inspect d e z o => exact ih _

def machineOut (m : TapeTM.Machine) :=
  OutputLaw.driver m.clock (full m.clock).clock (TMCall.emit m.table) 2
theorem exactOutput (m : TapeTM.Machine) (x : Bits) :
    (run (machineOut m) x []).snd = (TapeTM.result m x []).snd :=
  by
    unfold machineOut
    rw [OutputLaw.empty (client m x)]
    exact congrArg Prod.snd (defaultBits m.table (m.clock.bound x.length) (TapeTM.start x))
#print axioms client
#print axioms defaultBits
#print axioms exactOutput
end SatReview.Gen.Hist.VM.TMCall
