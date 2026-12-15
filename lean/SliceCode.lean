import TrialRuntime
namespace SatReview.Gen.Hist.VM
open Names
-- Registers 4 and 5 shuttle the level. Reuse the header counter for each row.
def sliceBlock : Listing :=
  [Ins.take 3 2 1 1, Ins.put 4 false 0] ++ (roundHeader.map (relocate 2) ++
  [Ins.take 4 11 10 10, .put 5 false 2,
   .take 3 15 12 12, .take 2 11 13 14, .put 4 false 11, .put 4 true 11,
   .take 4 18 16 17, .put 1 false 15, .put 1 true 15,
   .take 5 20 19 19, .put 3 false 18])

theorem sliceHeader : Includes sliceBlock 2 roundHeader := by
  have h := placed sliceBlock
  unfold sliceBlock at h
  exact (placedParts (placedParts h).right).left

theorem levelMove (x b : Bits) (j k : Nat) (r : Bank) :
    Route sliceBlock ⟨0,x::[]::b::tally j::tally k::r⟩ (2*j+1)
      ⟨2,x::[]::b::[]::tally (j+k)::r⟩ := by
  induction j generalizing k with
  | zero =>
    rw [Nat.zero_add k]
    exact pull3 (show At sliceBlock 0 (.take 3 2 1 1) from rfl) x [] b [] _
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*j),Nat.add_assoc,Nat.succ_add j k]
    have a := pull3 (show At sliceBlock 0 (.take 3 2 1 1) from rfl) x [] b (tally (j+1)) (tally k::r)
    have u := Route.one (Step.put [x,[],b,tally j] (tally k) r
      (show At sliceBlock 1 (.put 4 false 0) from rfl))
    exact (a.join u).join (ih (k+1))

theorem levelBack (x y b : Bits) (j k : Nat) (r : Bank) :
    Route sliceBlock ⟨18,x::y::b::tally k::[]::tally j::r⟩ (2*j+1)
      ⟨20,x::y::b::tally (j+k)::[]::[]::r⟩ := by
  induction j generalizing k with
  | zero =>
    rw [Nat.zero_add k]
    exact Route.one (Step.take [x,y,b,tally k,[]] [] r (show At sliceBlock 18 (.take 5 20 19 19) from rfl))
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*j),Nat.add_assoc,Nat.succ_add j k]
    have a := Route.one (Step.take [x,y,b,tally k,[]] (tally (j+1)) r
      (show At sliceBlock 18 (.take 5 20 19 19) from rfl))
    have u := push3 (show At sliceBlock 19 (.put 3 false 18) from rfl) x y b (tally k) ([]::tally j::r)
    exact (a.join u).join (ih (k+1))
#print axioms sliceHeader
#print axioms levelMove
#print axioms levelBack
end SatReview.Gen.Hist.VM
