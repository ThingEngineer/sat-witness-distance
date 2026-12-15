import CharacterBorrow
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def countCode : Listing := [.take 4 3 1 2,.put 5 true 0,.put 4 false 3,
  .take 5 5 4 4,.put 4 true 3]
def mem (w : Bits) (k : Nat) (r : Bank) := arena (w::ones k::r)
theorem unroll (w : Bits) (k : Nat) (r : Bank) :
    Route countCode ⟨3,Character.mem w (k+1) r⟩ 2 ⟨3,Character.mem (true::w) k r⟩ := by
  have a := pull5 (show At countCode 3 (.take 5 5 4 4) from rfl)
    [] [] [] [] w (ones (k+1)) r
  exact a.join (push4 (show At countCode 4 (.put 4 true 3) from rfl) _ _ _ _ _ _)
theorem decrement (w : Bits) (k : Nat) (r : Bank) :
    Route countCode ⟨0,Character.mem w k r⟩ (4*w.length+2) ⟨3,Character.mem (dec w) k r⟩ := by
  have l : At countCode 0 (.take 4 3 1 2) := rfl
  induction w generalizing k with
  | nil => exact (pull4 l [] [] [] [] [] (ones k::r)).weaken (by decide)
  | cons b w ih =>
    have t := pull4 l [] [] [] [] (b::w) (ones k::r)
    rw [List.length_cons,Nat.mul_succ]
    cases b with
    | true =>
      exact (t.join (push4 (show At countCode 2 (.put 4 false 3) from rfl) _ _ _ _ _ _)).weaken
        (Nat.le_add_left _ _)
    | false =>
      have a := t.join (push5 (show At countCode 1 (.put 5 true 0) from rfl) _ _ _ _ _ _ _)
      have z := (a.join (ih (k+1))).join (Character.unroll (dec w) k r)
      rw [Nat.add_comm 2 (4*w.length+2)] at z
      exact z
def down : Forge.Block := ⟨countCode,_,lin 4 3⟩
theorem downOk {d : Nat} (w : Bits) (r : Bank) (h : w.length ≤ d) :
    Good d Character.down (w::[]::r) (dec w::[]::r) := by
  have t := pull5 (show At countCode 3 (.take 5 5 4 4) from rfl) [] [] [] [] (dec w) [] r
  exact ⟨((decrement w 0 r).join t).weaken (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h) 3)⟩
#print axioms unroll
#print axioms decrement
#print axioms downOk
end SatReview.Gen.Hist.VM.Character
