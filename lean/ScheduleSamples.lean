import ScheduleOffsets
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def before (q : Chance) (m : Program) (d : Input) (i : Nat) (b : Bits) :=
  finishState (blockWidthFor q m d) (chooseNext q m d) i (startStage d) b

theorem sampleRoom {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g)) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let x := before q m d i b
    i*t+t ≤ b.length ∧ shrinking q d x ∧
      stageBits q (stageCap q d) m (atStage d x) ≤ t := by
  have v := validBase g q m l
  let d := instanceAt q g
  let t := blockWidthFor q m d
  have u := Nat.le_trans (Nat.mul_le_mul_right t a) e
  rw [Nat.succ_mul] at u
  cases Nat.le.dest (Nat.le_of_lt a) with
  | intro j eq =>
    have z := v.right.right
    rw [← eq] at z
    have h := prefixBudget v.left v.right.left i j _ z b (Nat.le_trans (Nat.le_add_right _ _) u)
    exact ⟨u,h.left,tapeAllowance (fitsScale q d) m _ h.left⟩

theorem sampleExact {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g))
    (k : Nat) (v : k < sampleSize q (stageCap q (instanceAt q g))) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let u := queryTape m (atStage d (before q m d i b))
    let stage := (b.drop (i*t)).take t
    let sample := (b.drop (i*t+k*u)).take u
    (chunks u (sampleSize q (stageCap q d)) stage).get? k = some sample ∧
      sample.length = u ∧ i*t+k*u+u ≤ (i+1)*t := by
  have r := sampleRoom g q m l b e i a
  exact sampleOffset _ _ _ _ _ _ r.left r.right.right v
#print axioms sampleRoom
#print axioms sampleExact
end SatReview.Gen.Hist.VM.Schedule
