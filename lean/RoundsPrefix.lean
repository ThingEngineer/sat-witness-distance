import GuardedReached
namespace SatReview.Gen.Hist.VM.Rounds
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem dropped (x : Bits) (a b : Nat) :
    (x.drop a).drop b = x.drop (a+b) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    cases x with
    | nil => cases b <;> rfl
    | cons _ t => exact ih t
theorem advance (t : Nat) (f : HistoryState → Bits → HistoryState) (i : Nat)
    (v : HistoryState) (b : Bits) :
    finishState t f (i+1) v b =
      f (finishState t f i v b) (slice t i b) := by
  induction i generalizing v b with
  | zero => rw [slice,Nat.zero_mul]; rfl
  | succ i ih =>
    have e : slice t i (b.drop t) = slice t (i+1) b := by
      rw [slice,slice,dropped,Nat.succ_mul,Nat.add_comm t]
    exact (ih (f v (b.take t)) (b.drop t)).trans (congrArg (f _) e)
def current (q : Chance) (m : Program) (d : Input) (y x j s b : Bits) (i : Nat) (r : Bank) :=
  let t := blockWidthFor q m d
  Active.bank ⟨x,y,b.drop (i*t),j⟩ t s (before q m d i b) r
theorem stage {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (width : Width g) (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g)) (x j s : Bits) (r : Bank) :
    let d := instanceAt q g
    let y := putCNF g []
    Executes (Guarded.machine q m) (current q m d y x j s b i r)
      (current q m d y x j s b (i+1) r) := by
  dsimp only
  rw [current,current,before,before,advance]
  dsimp only
  rw [Nat.succ_mul,← dropped]
  exact Guarded.reached g q m width l b e i a x j s r
#print axioms dropped
#print axioms advance
#print axioms stage
end SatReview.Gen.Hist.VM.Rounds
