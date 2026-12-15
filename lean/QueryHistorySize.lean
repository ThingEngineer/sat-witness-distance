import QueryStorage
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem prefixStored {q : Chance} {base : Input} {m : Program} {t D : Nat}
    (a : VotingScale q base D) (o : LayoutOK base) (fit : stagesFit q t m base)
    (i j : Nat) (v : HistoryState) (h : budgeted q base (i+j) v) (u : stored D v)
    (b : Bits) (e : i*t ≤ b.length) :
    stored D (finishState t (chooseNext q m base) i v b) := by
  induction i generalizing b v with
  | zero => exact u
  | succ i ih =>
    rw [Nat.succ_mul,Nat.add_comm] at e
    have l := Nat.le_trans (Nat.le_add_right _ _) e
    have eq : i+1+j = 1+(i+j) := by rw [Nat.succ_add,Nat.add_comm 1]
    rw [eq] at h
    have z := prefixBudget o fit 1 (i+j) v h b (by rw [Nat.one_mul]; exact l)
    exact ih _ z (storedNext a h.left u m (b.take t)) _ (dropRoom _ _ _ e)

theorem reachedSize {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (k : i < stageCap q (instanceAt q g)) :
    let base := instanceAt q g
    (historyBits (before q m base i b)).length ≤ storage (votingScale q base) := by
  let d := instanceAt q g
  have a := fitsScale q d
  have v := validBase g q m l
  have u := sampleRoom g q m l b e i k
  have emptyStart : stored (votingScale q d) (startStage d) := by
    intro c h
    have r : c ∈ ([] : List MapData) := h
    cases r
  cases Nat.le.dest (Nat.le_of_lt k) with
  | intro j eq =>
    have z := v.right.right
    rw [← eq] at z
    exact historyBound a u.right.left (prefixStored a v.left v.right.left i j _ z emptyStart b
      (Nat.le_trans (Nat.le_add_right _ _) u.left))
#print axioms prefixStored
#print axioms reachedSize
end SatReview.Gen.Hist.VM.Query
