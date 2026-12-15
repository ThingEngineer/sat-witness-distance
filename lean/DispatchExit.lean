import DispatchHit
namespace SatReview.Gen.Hist.VM.Dispatch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def finish : Listing :=
  [.take 5 25 1 2,.take 5 25 1 1] ++ (hit.code.map (relocate 2) ++ [.take 4 26 26 26])
theorem layout : Dispatch.finish.length = 25 ∧ hit.code.length = 22 := ⟨rfl,rfl⟩
theorem discard (x z j v : Bits) :
    Route Dispatch.finish ⟨1,pending x z j v⟩ (v.length+1) ⟨25,pending x z j []⟩ := by
  have a : At Dispatch.finish 1 (.take 5 25 1 1) := rfl
  induction v with
  | nil => exact pull5 a x [] z j [] [] _
  | cons t v ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ v.length)]
    cases t <;> exact (pull5 a x [] z j [] (_::v) _).join ih
theorem success (x z j w : Bits) :
    Route Dispatch.finish ⟨2,pending x z j w⟩
      (hit.clock.bound (VM.pack (pending x z j w)).length+1) (VM.ready 26 6 x w) := by
  have b : Includes Dispatch.finish 2 hit.code :=
    (placedParts (placedParts (a:=[Ins.take 5 25 1 2,Ins.take 5 25 1 1])
      (b:=hit.code.map (relocate 2) ++ [Ins.take 4 26 26 26]) (placed Dispatch.finish)).right).left
  have t := Runs.atPC (hitOk x z j w) b
  exact t.join (pull4 (show At Dispatch.finish 24 (.take 4 26 26 26) from rfl)
    w x [] [] [] (VM.zeros 6))
#print axioms layout
#print axioms discard
#print axioms success
end SatReview.Gen.Hist.VM.Dispatch
