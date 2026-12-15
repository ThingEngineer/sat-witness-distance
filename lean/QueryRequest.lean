import QuerySeven
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def compactFrom (q : Chance) (y : Bits) (x : HistoryState) : Option RowsIn :=
  match parse y with
  | none => none
  | some f => some (efficient (atStage (instanceAt q f.cnf) x))

-- An executable front end on bit strings, separate from the fixed
-- register listing. Reject direct-branch packets and inactive histories.
def rowsFor (q : Chance) (m : Program) (y code : Bits) : Option RowsIn :=
  if Selector.choose (Walsh.sideLength q) y then
    match decodeHistory code with
    | none => none
    | some v =>
      let period := 2^addr (params q m) y
      if period + period ≤ v.snd then compactFrom q y v else none
  else none

theorem addressExact {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program) :
    addr (params q m) (putCNF g []) = (instanceAt q g).r := by
  have a : Schedule.span (putCNF g []) = n+1+2+g.length := by
    unfold Schedule.span
    rw [countExact]
  rw [Schedule.addr,Schedule.width,dim,a]
  exact (Walsh.packedBits g (Walsh.dimension (n+1) g.length) (Walsh.sideLength q)).symm

theorem applyHistory {n : Nat} (g : CNF (n+1)) (w : Width g) (q : Chance) (m : Program)
    (l : fitsAddress q g) (v : HistoryState) (u : threshold (instanceAt q g) ≤ v.snd) :
    rowsFor q m (putCNF g []) (historyBits v) =
      some (compact (atStage (instanceAt q g) v)) := by
  rw [rowsFor,chooseExact,voteYes _ _ _ l,if_pos rfl,roundtrip]
  dsimp only
  unfold threshold at u
  rw [addressExact,if_pos u,compactFrom,parseExact g w]
  dsimp only
  rw [efficientExact]

theorem inactiveSkip {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (l : fitsAddress q g) (v : HistoryState) (u : v.snd < threshold (instanceAt q g)) :
    rowsFor q m (putCNF g []) (historyBits v) = none := by
  rw [rowsFor,chooseExact,voteYes _ _ _ l,if_pos rfl,roundtrip]
  dsimp only
  unfold threshold at u
  rw [addressExact,if_neg (Nat.not_le_of_gt u)]

theorem directSkip (q : Chance) (m : Program) (y code : Bits)
    (l : Selector.choose (Walsh.sideLength q) y = false) : rowsFor q m y code = none := by
  rw [rowsFor,l,if_neg (by decide : ¬ false = true)]
#print axioms addressExact
#print axioms applyHistory
#print axioms inactiveSkip
#print axioms directSkip
end SatReview.Gen.Hist.VM.Query
