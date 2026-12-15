import QueryParameters
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Count without reading any bit outside the supplied stage. Restore
-- the tape on success. On underflow drain both counters and tag register 0.
def probe : Listing :=
  [.take 4 4 1 1,.take 3 7 2 3,.put 5 false 0,.put 5 true 0,
   .take 5 10 5 6,.put 3 false 4,.put 3 true 4,
   .take 4 8 7 7,.take 5 9 8 8,.put 0 true 10]
def probing (b : Bits) (a : Nat) (v : Bits) (r : Bank) : Bank :=
  []::[]::[]::b::tally a::v::r

theorem probeRestore (b v : Bits) (r : Bank) :
    Route probe ⟨4,probing b 0 v r⟩ (2*v.length+1) ⟨10,probing (rev v b) 0 [] r⟩ := by
  have e : At probe 4 (.take 5 10 5 6) := rfl
  induction v generalizing b with
  | nil => exact pull5 e _ _ _ _ _ [] _
  | cons u v ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*v.length),Nat.add_assoc]
    have p := pull5 e [] [] [] b [] (u::v) r
    cases u with
    | false => exact (p.join (Route.one (Step.put [[],[],[]] b ([]::v::r)
        (show At probe 5 (.put 3 false 4) from rfl)))).join (ih _)
    | true => exact (p.join (Route.one (Step.put [[],[],[]] b ([]::v::r)
        (show At probe 6 (.put 3 true 4) from rfl)))).join (ih _)

theorem probeStep (a : Nat) (b v : Bits) (r : Bank) (u : Bool) :
    Route probe ⟨0,probing (u::b) (a+1) v r⟩ 3 ⟨0,probing b a (u::v) r⟩ := by
  have p := (pull4 (show At probe 0 (.take 4 4 1 1) from rfl)
    [] [] [] (u::b) (tally (a+1)) (v::r)).join
      (pull3 (show At probe 1 (.take 3 7 2 3) from rfl) _ _ _ (u::b) _)
  cases u with
  | false => exact p.join (push5 (show At probe 2 (.put 5 false 0) from rfl) _ _ _ _ _ _ _)
  | true => exact p.join (push5 (show At probe 3 (.put 5 true 0) from rfl) _ _ _ _ _ _ _)
#print axioms probeRestore
#print axioms probeStep
end SatReview.Gen.Hist.VM.Query
