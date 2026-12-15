import RestoreRankStep
namespace SatReview.Gen.Hist.VM.RestoreRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def space (u : Nat) := (2*u+1)*19+u
def spaceCost : Budget space := together ((lin 2 1).mul (Budget.fixed 19)) Budget.size
variable {x w d k n : Nat} {t z : Bits} {r : Bank}
theorem room (i : x < 2^d) (l : t.length ≤ d) (p : (Roster.ticks (2^w)).length ≤ d)
    (b : (VM.pack r).length ≤ d) :
    Flow.mass (cellsAt x t w r) ≤ space d := by
  let cells := arena (cellsAt x t w [])
  have a : (Forge.binary x).length ≤ d := bitsBound i x
  have u : ∀ y, y ∈ cells → y.length ≤ d := by
    repeat (apply Series.cell; first | exact Nat.zero_le _ | assumption)
    intro y h
    cases h
  exact Nat.le_trans (Series.rooms cells r u) (Nat.add_le_add_left b _)
theorem follow {ms : List MapData} (h : Chain w ms n k) (e : k ≤ 2^d)
    (j : x < n) (l : (putList putMap ms z).length ≤ d)
    (p : (Roster.ticks (2^w)).length ≤ d) (b : (VM.pack r).length ≤ d) :
    Forge.Walk (space d) 8 RestoreRank.unit ms.length (cellsAt x (putList putMap ms z) w r)
      (cellsAt (rebuild w ms x) (false::z) w r) := by
  induction h generalizing x with
  | start => exact Forge.Walk.nil _ _ _ _
  | @push ms m n a k u v ih =>
    let t := putList putMap ms z
    have g : (putMap m t).length ≤ d := Nat.le_of_succ_le l
    have w0 := Nat.lt_of_lt_of_le j (Nat.le_trans (sizeOrder u) (Nat.le_trans (chainBound v) e))
    have f := one u.left x t r (RestoreRank.room w0 g p b)
    have c := f.append (ih e (stepBound u j) (Nat.le_trans (mapMonotone m t) g))
    rw [Nat.add_comm 1] at c
    exact c
#print axioms room
#print axioms follow
end SatReview.Gen.Hist.VM.RestoreRank
