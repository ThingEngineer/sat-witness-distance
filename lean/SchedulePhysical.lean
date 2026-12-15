import ScheduleNative
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def entry (h : Head) (k : Nat) := start h ([]::zeros k)

theorem packetBound (h : Head) (k : Nat) : h.y.length ≤ (pack (entry h k)).length := by
  have e : entry h k = h.x::h.y::h.tape::h.level::zeros (k+8) := rfl
  rw [e,pack,frameLength,pack,frameLength]
  have z := Nat.mul_le_mul_right h.y.length (show 1 ≤ 2 by decide)
  rw [Nat.one_mul] at z
  exact Nat.le_trans (Nat.le_trans (Nat.le_trans z (Nat.le_succ _)) (Nat.le_add_right _ _))
    (Nat.le_add_left _ _)

def compiled (p : Params) (k : Nat) := compile (k+11) (closed (planner p))
def origin (p : Params) (h : Head) (k : Nat) :=
  physical (k+11) (closed (planner p)) ⟨0,entry h k⟩

theorem plannerPhysical (p : Params) (h : Head) (k : Nat) (tape : Bits) :
    let s := (pack (entry h k)).length
    let d := (plannerFee p).clock
    rawTime d s ≤ (nativeFee d).clock.bound s ∧
      execute (compiled p k) (rawTime d s) (origin p h k) tape =
        (true,pack (paid p h (zeros k))) :=
  native (plannerRun p h (zeros k)) (plannerFee p).clock
    (monotoneClock _ (packetBound h k)) (k+11) tape

theorem physicalExact {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (x a z : Bits) (j k : Nat) (tape : Bits) (l : a.length = coinBudget q m (instanceAt q g)) :
    let p := params q m
    let h := packet x (putCNF g []) (a++z) j
    let s := (pack (entry h k)).length
    let d := (plannerFee p).clock
    let base := instanceAt q g
    let t := stageAllowance q m (votingScale q base)
    let xs := chunks t (stageCap q base) a
    execute (compiled p k) (rawTime d s) (origin p h k) tape =
      (true,pack (mem (packet x (putCNF g []) z j) t 0 []
        (inputs (putCNF g []) (play logStep xs []::zeros k)))) ∧
      unpackLog (stageCap q base) (play logStep xs []) [] = (xs,[]) ∧
      replay q m base xs = lastVote q t m base a := by
  have u := exactSplit g q m a z l
  have r := (plannerPhysical (params q m) (packet x (putCNF g []) (a++z) j) k tape).right
  have v := replayExact g q m a
  have e := decodeTrace (allot (params q m) (putCNF g [])) (rounds (params q m) (putCNF g [])) a
  have f := u.left
  unfold sequence at f
  unfold paid history transcript at r
  unfold packet at r
  dsimp only at r
  rw [u.right.right,f,allotExact,roundsExact] at r
  rw [sequence,allotExact,roundsExact] at v
  rw [transcript,allotExact,roundsExact] at e
  exact ⟨r,e,v⟩
#print axioms packetBound
#print axioms plannerPhysical
#print axioms physicalExact
end SatReview.Gen.Hist.VM.Schedule
