import RoundsSpace
namespace SatReview.Gen.Hist.VM.Rounds
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def state (q : Chance) (m : Program) (d : Input) (y x j s b : Bits) (i k : Nat) (r : Bank) :=
  current q m d y x j s b i (Roster.ticks k::r)
theorem walk {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (width : Width g) (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (x j s : Bits) (r : Bank) {u : Nat} (h : Cover x (putCNF g []) b j s (blockWidthFor q m (instanceAt q g)) u)
    (z : (VM.pack (Roster.ticks (stageCap q (instanceAt q g))::r)).length ≤ u)
    (i k : Nat) (a : i+k = stageCap q (instanceAt q g)) :
    let d := instanceAt q g
    let y := putCNF g []
    Forge.Walk (space (bound q m u)) 48 (unit (Guarded.machine q m)) i
      (state q m d y x j s b 0 (stageCap q d) r) (state q m d y x j s b i k r) := by
  let d := instanceAt q g
  let t := blockWidthFor q m d
  dsimp only
  induction i generalizing k with
  | zero =>
    rw [Nat.zero_add] at a
    rw [a]
    exact Forge.Walk.nil _ _ _ _
  | succ i ih =>
    rw [Nat.succ_add] at a
    have p : i < stageCap q d := Nat.lt_of_lt_of_eq (Nat.succ_le_succ (Nat.le_add_right i k)) a
    have c := stage g q m width l b e i p x j s (Roster.ticks k::r)
    have v : u ≤ bound q m u := Nat.le_add_right _ _
    have w : k ≤ stageCap q d := Nat.le_trans (Nat.le_succ _)
      (Nat.le_trans (Nat.le_add_left _ i) (Nat.le_of_eq a))
    have yb := size g q m l b e i p h.a1
    have f := Nat.le_trans (tailLess _ r w z) v
    have jx := Rounds.room (liftCover h v) (i*t) yb f
    exact (ih (k+1) a).append (turn c jx)
#print axioms walk
end SatReview.Gen.Hist.VM.Rounds
