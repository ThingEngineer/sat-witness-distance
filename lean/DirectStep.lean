import DirectBorrow
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
theorem fullWord (n : Nat) : (ones n).length = n ∧ val (ones n)+1 = 2^n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    refine ⟨congrArg Nat.succ ih.left,?_⟩
    rw [ones,valCons,Nat.pow_succ,Nat.mul_comm (2^n),← ih.right,Nat.mul_succ,
      show bit true = 1 from rfl,Nat.add_comm 1]

def stepTime (s : Nat) := borrowTime s + (s+1)

theorem countdown (x y b j w : Bits) (r : Bank) (l : w.length ≤ y.length) :
    (val w = 0 ∧ Route code ⟨42,bank x y b j w r⟩ (stepTime y.length)
      ⟨48,bank x y b j [] r⟩) ∨
    (∃ z, val w = val z+1 ∧ z.length = w.length ∧
      Route code ⟨42,bank x y b j w r⟩ (stepTime y.length) ⟨16,bank x y b j z r⟩) := by
  have e : borrowTime w.length ≤ borrowTime y.length :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 4 l) _
  cases subtractOne x y b j r w 0 with
  | inl a =>
    have h := drain [] tag47 (ones w.length)
      ([]::[]::[]::[]::saved (rev x []) (rev y []) (rev b []) (rev j []) [] r)
    rw [(fullWord w.length).left] at h
    exact Or.inl ⟨a.left,(a.right.join h).weaken (Nat.add_le_add e (Nat.succ_le_succ l))⟩
  | inr a =>
    cases a with
    | intro z h =>
      have u := take0 tag45 [] ([]::[]::[]::[]::saved (rev x []) (rev y []) (rev b []) (rev j []) z r)
      exact Or.inr ⟨z,h.left,h.right.left,(h.right.right.join u).weaken
        (Nat.add_le_add e (Nat.succ_pos _))⟩
#print axioms fullWord
#print axioms countdown
end SatReview.Gen.Hist.VM.Direct
