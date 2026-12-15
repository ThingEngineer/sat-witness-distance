import PlacedHelpers
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {p j k : Nat} {s : PairSite} {b : Box}

theorem outsideCells (l : LayoutOK d) (z : Word (owners d).length)
    (a : Located d p j (converted d).next (record d).next s)
    (h : Aligned (bitsUsed s.x) b) (u : InGrid p b)
    (lt : k < (record d).next) (f : k < s.rightRun.next ∨ s.output.next ≤ k) :
    diag (placedCharge d z p j k) b = off (placedCharge d z p j k) b := by
  cases Nat.lt_or_ge k (converted d).next with
  | inl r => exact placedConverter l z p j h r
  | inr r =>
    have q (e : k < s.start ∨ s.output.next ≤ k) :
        diag (placedCharge d z p j k) b = off (placedCharge d z p j k) b := by
      cases a.other k r lt e with
      | intro t w => exact quietPlaced l z u w.left w.right
    cases f with
    | inr v => exact q (Or.inr v)
    | inl v =>
      cases Nat.lt_or_ge k s.start with
      | inl m => exact q (Or.inl m)
      | inr m => exact placedAxes l z a.ok h m v

theorem sumAround {a c : Nat → Nat} {n : Nat}
    (s : PairSite) (hi : s.output.next ≤ n)
    (h : ∀ k, k < n → (k < s.rightRun.next ∨ s.output.next ≤ k) → a k = c k) :
    delta (sumFirst a n) (sumFirst c n) =
      delta (sumFirst (fun i => sumFirst (fun j => a (s.cell i j)) s.rightRun.value.length)
        s.leftRun.value.length)
        (sumFirst (fun i => sumFirst (fun j => c (s.cell i j)) s.rightRun.value.length)
        s.leftRun.value.length) := by
  have size : s.output.next = s.rightRun.next + s.leftRun.value.length*s.rightRun.value.length :=
    (patchSize _ _ _).left
  have l : s.rightRun.next ≤ s.output.next := by rw [size]; exact Nat.le_add_right _ _
  cases Nat.le.dest hi with
  | intro r e =>
    have v := sumCongr a c s.rightRun.next
      (fun k t => h _ (Nat.lt_of_lt_of_le t (Nat.le_trans l hi)) (Or.inl t))
    have q := sumCongr (fun k => a (s.output.next+k)) (fun k => c (s.output.next+k)) r
      (fun k t => h _ (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left t _) e)
        (Or.inr (Nat.le_add_right _ _)))
    rw [← e,breakSum,breakSum c,q,deltaShift,size,breakSum,breakSum c,v,
      Nat.add_comm (sumFirst c s.rightRun.next),Nat.add_comm (sumFirst c s.rightRun.next),
      deltaShift,gridSum,gridSum]
    rfl
#print axioms outsideCells
#print axioms sumAround
end SatReview.Gen.Hist
