import DetGuestClock
namespace SatReview.Gen.Hist.VM.DetGuest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def duplicate : Listing := [.take 2 5 1 3,.put 1 false 2,.put 4 false 0,
  .put 1 true 4,.put 4 true 0]

theorem duplicateRun (a b c : Bits) (r : Bank) :
    Runs duplicate ([]::b::a::[]::c::r) (3*a.length+1)
      ([]::rev a b::[]::[]::rev a c::r) := by
  have u : At duplicate 0 (.take 2 5 1 3) := rfl
  induction a generalizing b c with
  | nil => exact Route.one (Step.take [[],b] [] ([]::c::r) u)
  | cons x a ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*a.length),Nat.add_assoc]
    have h := Route.one (Step.take [[],b] (x::a) ([]::c::r) u)
    cases x with
    | false =>
      exact ((h.join (Route.one (Step.put [[]] b (a::[]::c::r)
        (show At duplicate 1 (.put 1 false 2) from rfl)))).join
        (push4 (show At duplicate 2 (.put 4 false 0) from rfl)
          [] (false::b) a [] c r)).join (ih (false::b) (false::c))
    | true =>
      exact ((h.join (Route.one (Step.put [[]] b (a::[]::c::r)
        (show At duplicate 3 (.put 1 true 4) from rfl)))).join
        (push4 (show At duplicate 4 (.put 4 true 0) from rfl)
          [] (true::b) a [] c r)).join (ih (true::b) (true::c))

def copy : Piece := ⟨connect (Query.transfer 0 2) duplicate,
    (together (lin 2 1) (lin 3 1)).clock⟩
theorem copyOk (x : Bits) (r : Bank) :
    Active.RunsOn DetGuest.copy (x::[]::[]::[]::[]::r) ([]::x::[]::[]::x::r) := by
  have h : PairAt 0 2 (fun a b => a::[]::b::[]::[]::r) :=
    ⟨fun b => ⟨[],[]::b::[]::[]::r,rfl,fun _ => rfl⟩,
      fun a => ⟨[a,[]],[]::[]::r,rfl,fun _ => rfl⟩⟩
  have z := duplicateRun (rev x []) [] [] r
  rw [undo,revLen,List.length_nil,Nat.add_zero] at z
  exact Runs.grow ((movePair h x).thenRun z)
    (Nat.le_trans ((together (lin 2 1) (lin 3 1)).covers x.length)
      (monotoneClock _ (frameFits x _).left))
#print axioms duplicateRun
#print axioms copyOk
end SatReview.Gen.Hist.VM.DetGuest
