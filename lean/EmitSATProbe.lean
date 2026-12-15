import EmitSATWalk
namespace SatReview.Gen.Hist.VM.EmitSAT
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
def probe : Listing :=
  [.take 1 5 1 2,.put 1 false 4,.put 1 true 3,.put 4 false 4,.put 4 false 5,.put 4 false 6]
theorem test (z x y s : Bits) (r : Bank) :
    Runs probe (mem (EmitSAT.head z x y) 0 0 s r) 5
      (mem (EmitSAT.head z x y) (Numbered.tag false (x.get? 0)) 0 s r) := by
  let t : Bank := []::[]::s::r
  have u := Route.one (Step.take [z] x (y::[]::[]::t)
    (show At probe 0 (.take 1 5 1 2) from rfl))
  have v := push4 (show At probe 5 (.put 4 false 6) from rfl) z x y []
  have w := push4 (show At probe 4 (.put 4 false 5) from rfl) z x y []
  cases x with
  | nil => exact (u.join (v [] t)).weaken (by decide : 2 ≤ 5)
  | cons b x =>
    cases b with
    | false =>
      have h := u.join (Route.one (Step.put [z] x (y::[]::[]::t)
        (show At probe 1 (.put 1 false 4) from rfl)))
      exact ((h.join (w [] t)).join (v [false] t)).weaken (by decide : 4 ≤ 5)
    | true =>
      have h := u.join (Route.one (Step.put [z] x (y::[]::[]::t)
        (show At probe 2 (.put 1 true 3) from rfl)))
      exact ((h.join (push4 (show At probe 3 (.put 4 false 4) from rfl)
        z (true::x) y [] [] t)).join (w [false] t)).join (v [false,false] t)

theorem back (z x y s : Bits) (k : Nat) (r : Bank) :
    Runs (Query.transfer 2 1) (mem (EmitSAT.head z x y) k 0 s r) (2*y.length+1)
      (mem (EmitSAT.head z (rev y x) []) k 0 s r) := by
  let t := []::tally k::[]::[]::s::r
  exact Query.transferRun (fun u v => z::v::u::t)
    (fun v => ⟨[z,v],t,rfl,fun _ => rfl⟩) (fun u => ⟨[z],u::t,rfl,fun _ => rfl⟩) y x
#print axioms test
#print axioms back
end SatReview.Gen.Hist.VM.EmitSAT
