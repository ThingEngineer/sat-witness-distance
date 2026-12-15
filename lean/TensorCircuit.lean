import TensorEntry
namespace SatReview.Gen.Hist
open Names
variable {a : Env} {i t : Nat} {xs : Signals} {bs : Axis}

theorem oneEntry (b : Block) (t j : Nat) : tensorEntry [b] j t = blockEntry b j t := by
  have eq : 1*j+0 = j := Nat.one_mul _
  have u := qrAt (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 0) eq
  rw [tensorEntry,tensorWidth,← u.left,tensorEntry]
  cases blockEntry b j t <;> rfl

theorem tensorCircuit (pos : 0 < i) (scope : InScope allNames i xs)
    (shape : completeAxis bs) (space : bitsUsed bs ≤ xs.length)
    (h : carries a xs t) (ok : valid a (axisRun xs bs i).rows) :
    represents a (axisRun xs bs i).value (tensorWidth bs)
      (fun j => tensorEntry bs j t) := by
  induction bs generalizing xs i t with
  | nil =>
    refine ⟨rfl,?_⟩
    intro j hj
    have u : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    rw [u]
    have e : active a root = true := by unfold active; cases av a root <;> rfl
    exact e
  | cons b bs ih =>
    rw [usedCons] at space
    have le := Nat.le_trans (Nat.le_add_right _ _) space
    let p := fixedTable (xs.take b.width) b i
    have g : i ≤ p.next := (fixedDet pos (taking scope b.width)
      (b:=b) (by unfold rowOK; rw [takeLen _ _ le]; exact shape.left)).run.grows
    cases bs with
    | nil =>
      have v := (joinValid a p.rows []).mp ok
      have l := blockRep pos scope shape.left le h v.left
      have w : tensorWidth [b] = blockWidth b := Nat.mul_one _
      rw [w]
      refine ⟨l.left,?_⟩
      intro j hj
      exact (l.right j hj).trans (oneEntry b t j).symm
    | cons c cs =>
      let q := axisRun (xs.drop b.width) (c::cs) p.next
      have u := (joinValid a p.rows (q.rows ++ (pairsOf timesRel p.value q.value q.next).rows)).mp ok
      have v := (joinValid _ _ _).mp u.right
      have left := blockRep pos scope shape.left le h u.left
      have right := ih (Nat.lt_of_lt_of_le pos g) (raiseScope (dropping scope b.width) g)
        shape.right (dropEnough xs space) (dropCarries h _) v.left
      exact pairRep left right v.right

#print axioms oneEntry
#print axioms tensorCircuit
end SatReview.Gen.Hist
