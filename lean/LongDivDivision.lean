import LongDivInvariant
namespace SatReview.Gen.Hist.VM.LongDiv
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem process {d k : Nat} (l : k+1 ≤ d) (x t z : Bits) (r : Bank) :
    ∃ q i j, Invariant (k+1) (Selector.val x) q i j ∧
      Forge.Walk d 0 step x.length (desk (frame (rev x t) z) [] 0 k r)
        (desk (frame t z) q i j r) := by
  induction x generalizing t with
  | nil =>
    refine ⟨[],0,k,⟨True.intro,by rw [Nat.zero_add],rfl⟩,Forge.Walk.nil _ _ _ _⟩
  | cons b x ih =>
    match ih (b::t) with
    | ⟨q,i,j,h,u⟩ =>
      match bitStep (frame t z) r b h l with
      | ⟨a,n,s,f,v⟩ => exact ⟨a,n,s,f,u.append v⟩
def runCode := each 0 step
def output (z q : Bits) (i j : Nat) (r : Bank) := desk z q i j r
theorem divMod {d k : Nat} (l : k+1 ≤ d) (x z : Bits) (r : Bank) (m : x.length ≤ d) :
    ∃ j, Selector.val x%(k+1)+j = k ∧
      Good d runCode (desk (packetWord x z) [] 0 k r)
        (output z (Forge.binary (Selector.val x/(k+1))) (Selector.val x%(k+1)) j r) := by
  match process l x [] z r with
  | ⟨q,i,j,h,u⟩ =>
    have a := Nat.succ.inj h.right.left
    have w : i < k+1 := Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq a))
    have e := qrAt (Nat.succ_pos k) w ((Nat.add_comm _ _).trans h.right.right.symm)
    have v := Forge.Walk.exit [] z (q::[Revise.live q]::[]::LongDiv.pair i j ([]::r)) u m
    have y := Revise.unique h.left e.left
    rw [y,e.right] at v
    rw [e.right] at a
    exact ⟨j,a,v⟩
#print axioms process
#print axioms divMod
end SatReview.Gen.Hist.VM.LongDiv
