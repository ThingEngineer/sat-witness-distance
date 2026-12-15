import SearchRanksStep
namespace SatReview.Gen.Hist.VM.SearchRanks
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def cap (u : Nat) := u+(2*u+1)
def space (u : Nat) := (2*cap u+1)*24+u
def price : Budget space :=
  together ((together ((Budget.fixed 2).mul (together Budget.size (lin 2 1)))
    (Budget.fixed 1)).mul (Budget.fixed 24)) Budget.size
theorem lower (u : Nat) : u ≤ space u := Nat.le_add_left _ _
structure Fits {n : Nat} (g : CNF n) (w : Nat) (ms : List MapData) (k : Nat)
    (r : Bank) (u : Nat) : Prop where
  period : (Roster.ticks (2^w)).length ≤ u
  size : (Roster.ticks n).length ≤ u
  source : (putCNF g []).length ≤ u
  maps : (putList putMap ms []).length ≤ u
  rest : (VM.pack (Roster.ticks k::r)).length ≤ u
variable {n w i k u : Nat} {g : CNF n} {ms : List MapData} {r : Bank}
theorem answerSize (l : n ≤ u) : (answer g w ms i).length ≤ cap u := by
  rw [answer]
  cases Hist.scan g w ms i with
  | none => exact Nat.zero_le _
  | some j =>
    dsimp only [saved,packetWord,Direct.word]
    rw [frameLength,revLen,serializeLength,List.length_nil]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 l)) (Nat.le_add_left _ _)
theorem room (h : Fits g w ms k r u) (l : i ≤ k) {j : Nat} (t : j ≤ k) :
    Flow.mass (desk g w ms i i (Roster.ticks j::r)) ≤ space u := by
  let cells := arena (desk g w ms i i [])
  have m : u ≤ cap u := Nat.le_add_right _ _
  have p := Nat.le_trans h.period m
  have a := Nat.le_trans h.size m
  have b := Nat.le_trans h.source m
  have c := Nat.le_trans h.maps m
  have x := Nat.le_trans (binSize i) (Nat.le_trans l (Nat.le_trans (Rounds.count k r h.rest) m))
  have y : (answer g w ms i).length ≤ cap u := answerSize (Character.marks h.size)
  have f : ∀ z, z ∈ cells → z.length ≤ cap u := by
    repeat (apply Series.cell; first | exact Nat.zero_le _ | assumption)
    intro z e
    cases e
  exact Nat.le_trans (Series.rooms cells _ f) (Nat.add_le_add_left (Rounds.tailLess k r t h.rest) _)
#print axioms lower
#print axioms answerSize
#print axioms room
end SatReview.Gen.Hist.VM.SearchRanks
