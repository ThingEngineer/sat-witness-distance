import SavedAnswers
namespace SatReview.Gen.Hist.VM
open Names
def voteFrom (p : Chance) (A : Nat) (d : Input) (i : Nat) (w : Bits) :=
  decide ((markMean p+1)*sampleSize p A ≤ markScale p*countFrames (fromSaved d i) (sampleSize p A) w)

theorem voteSaved (p : Chance) (A : Nat) (m : Program) (d : Input) (b : Bits)
    (e : stageBits p A m d ≤ b.length) (i : Nat) :
    voteFrom p A d i (voteRecords p A m d b) = vote p A m d b i := by
  have l := splitTape _ b e
  have u := prefixSlices (queryTape m d) (sampleSize p A) _ (b.drop (stageBits p A m d))
    l.left.symm (coinMarks m d i)
  rw [l.right] at u
  have a := countSaved d i m (sampleSize p A) 0 b []
  dsimp only at a
  rw [Nat.add_zero,countFrames,Nat.zero_add,u] at a
  unfold voteFrom voteRecords vote stageMark eligible
  rw [a]

theorem prepareMono {s t a b : Nat} (h : s ≤ a) (l : t ≤ b) :
    prepareTime s t ≤ prepareTime a b := by
  have u := Nat.succ_le_succ (Nat.mul_le_mul_left 2 l)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.succ_le_succ (Nat.mul_le_mul_left 4 l)) 1) u) u)
    (Nat.succ_le_succ (Nat.mul_le_mul_left 3 h))) (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h))

theorem batchMono {s t k a b j : Nat} (h : s ≤ a) (l : t ≤ b) (p : k ≤ j) :
    batchTime s t k ≤ batchTime a b j := by
  have u := Nat.succ_le_succ (Nat.mul_le_mul_left 2 l)
  have z : spaceTime s t ≤ spaceTime a b :=
    Nat.add_le_add (Nat.add_le_add l (Nat.add_le_add_right h _)) u
  have w : saveLimit (spaceTime s t) ≤ saveLimit (spaceTime a b) :=
    Nat.add_le_add (Nat.succ_le_succ z) (saveMono z z z)
  exact Nat.succ_le_succ (Nat.mul_le_mul (Nat.add_le_add (prepareMono h l) (Nat.add_le_add u w)) p)
#print axioms voteSaved
#print axioms prepareMono
#print axioms batchMono
end SatReview.Gen.Hist.VM
