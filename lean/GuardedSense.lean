import GuardedTest
namespace SatReview.Gen.Hist.VM.Guarded
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def detector : Listing := [.take 7 1 2 2,.put 4 false 3,.put 4 true 3]
def sense := unitBlock detector 2
def slot (y t x : Bits) (r : Bank) := []::y::t::x::r
theorem senseOk (d : Nat) (y t x : Bits) (r : Bank) :
    Good d sense (Guarded.slot y t x r) ([Revise.live x]::y::t::x.drop 1::r) := by
  have a := pull7 (show At detector 0 (.take 7 1 2 2) from rfl) [] [] [] [] [] y t x r
  cases x with
  | nil => exact ⟨a.join (push4 (show At detector 1 (.put 4 false 3) from rfl) _ _ _ _ _ _)⟩
  | cons b x =>
    cases b <;> exact ⟨a.join (push4 (show At detector 2 (.put 4 true 3) from rfl) _ _ _ _ _ _)⟩
def strip := each 7 (eat 3)
def rest (n : Nat) (r : Bank) := []::[]::[]::Roster.ticks n::r
theorem stripOk (d n : Nat) (y t x : Bits) (r : Bank) :
    Forge.Walk d 7 (eat 3) n (Guarded.slot y t x (rest n r))
      (Guarded.slot y t (x.drop n) (rest 0 r)) := by
  induction n generalizing x with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ n ih =>
    have p : Good d (eat 3) (Guarded.slot y t x (rest n r))
        (Guarded.slot y t (x.drop 1) (rest n r)) := by
      have h := pull7 (show At (eat 3).code 0 (.take 7 1 1 1) from rfl)
        [] [] [] [] [] y t x (rest n r)
      cases x with
      | nil => exact ⟨h⟩
      | cons b x => cases b <;> exact ⟨h⟩
    have u := once [[],y,t,x,[],[],[]] (Roster.ticks n) r p
    have g := u.append (ih (x.drop 1))
    rw [Nat.add_comm 1] at g
    cases x with
    | nil => cases n <;> exact g
    | cons b x => exact g
#print axioms senseOk
#print axioms stripOk
end SatReview.Gen.Hist.VM.Guarded
