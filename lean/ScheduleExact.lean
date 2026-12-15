import SchedulePlay
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def readBack (p : Params) (h : Head) :=
  unpackLog (rounds p h.y) (history p h) []

theorem recordExact (p : Params) (h : Head) :
    readBack p h = (sequence p h.y h.tape,[]) :=
  decodeTrace _ _ _

theorem paidPrefix (p : Params) (h : Head) :
    flatten (readBack p h).fst ++ h.tape.drop (total p h.y) = h.tape := by
  rw [recordExact]
  exact chunkRebuild _ _ _

def packet (x y b : Bits) (j : Nat) : Head := ⟨x,y,b,tally j⟩

variable {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program) (a z : Bits)

theorem exactSplit (l : a.length = coinBudget q m (instanceAt q g)) :
    let p := params q m
    let y := putCNF g []
    sequence p y (a++z) = sequence p y a ∧ flatten (sequence p y (a++z)) = a ∧
      (a++z).drop (total p y) = z := by
  rw [← totalExact g q m] at l
  exact partition _ _ _ _ l

theorem exactStage (l : a.length = coinBudget q m (instanceAt q g))
    (i : Nat) (v : i < stageCap q (instanceAt q g)) :
    let base := instanceAt q g
    let t := stageAllowance q m (votingScale q base)
    let xs := sequence (params q m) (putCNF g []) (a++z)
    xs.get? i = some ((a.drop (i*t)).take t) ∧ ((a.drop (i*t)).take t).length = t := by
  have u := (exactSplit g q m a z l).left
  dsimp only
  rw [u,sequence,allotExact,roundsExact]
  exact ⟨chunkAt _ _ _ _ v,chunkFull _ _ _ (Nat.le_of_eq l.symm) _ v⟩

theorem exactReplay (l : a.length = coinBudget q m (instanceAt q g)) (x : Bits) (j : Nat) :
    let base := instanceAt q g
    let h := packet x (putCNF g []) (a++z) j
    let p := params q m
    let final := replay q m base (readBack p h).fst
    asReply (h.tape.drop (total p h.y)) (extract (atStage base final) g) =
      asReply z (votedWitness q m base g a) := by
  have u := exactSplit g q m a z l
  dsimp only
  rw [recordExact]
  unfold packet
  dsimp only
  rw [u.left,u.right.right,replayExact]
  rfl
#print axioms recordExact
#print axioms paidPrefix
#print axioms exactSplit
#print axioms exactStage
#print axioms exactReplay
end SatReview.Gen.Hist.VM.Schedule
