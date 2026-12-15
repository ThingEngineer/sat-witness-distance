import SchedulePrefix
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- The required sample prefix is history dependent. Swapping its padding
-- changes neither the compiled batch's answer frames nor the final state.
theorem sameChoice (q : Chance) (m : Program) (d : Input) (x : HistoryState)
    (a b : Bits) (h : let k := stageBits q (stageCap q d) m (atStage d x)
      a.take k = b.take k) :
    chooseNext q m d x a = chooseNext q m d x b := by
  let A := stageCap q d
  let v := atStage d x
  let mark := fun (u : Bits) (j : Nat) => stageMark q A (queryTape m v) (coinMarks m v j) u
  have e : Hist.vote q A m v a = Hist.vote q A m v b := congrArg mark h
  unfold chooseNext voted keepVote
  rw [e]

theorem swapPadding (q : Chance) (m : Program) (d : Input) (i j t : Nat) (widthEq : t = blockWidthFor q m d)
    (u a l r z : Bits) (h : i*t = u.length)
    (left : (a++l).length = t) (right : (a++r).length = t)
    (k : a.length = stageBits q (stageCap q d) m (atStage d (before q m d i u))) :
    let v := atStage d (before q m d i u)
    let f := chooseNext q m d
    voteRecords q (stageCap q d) m v (a++l) = voteRecords q (stageCap q d) m v (a++r) ∧
      finishState t f (i+(j+1)) (startStage d) (u++((a++l)++z)) =
      finishState t f (i+(j+1)) (startStage d) (u++((a++r)++z)) := by
  subst t
  constructor
  · unfold voteRecords
    exact (savedPrefix _ _ _ _ _ _ l (Nat.le_of_eq k.symm)).trans
      (savedPrefix _ _ _ _ _ _ r (Nat.le_of_eq k.symm)).symm
  · dsimp only
    have e := sameChoice q m d (before q m d i u) (a++l) (a++r)
      ((firstBits _ _ k).trans (firstBits _ _ k).symm)
    unfold before at e
    rw [resume _ _ _ _ _ _ _ h,resume _ _ _ _ _ _ _ h,finishState,finishState,
      (tapeParts _ _ _ left).left,(tapeParts _ _ _ left).right,
      (tapeParts _ _ _ right).left,(tapeParts _ _ _ right).right,e]

theorem witnessPadding (q : Chance) (m : Program) (d : Input) (g : CNF d.n)
    (i j : Nat) (capEq : stageCap q d = i+(j+1)) (u a l r z : Bits)
    (h : i*blockWidthFor q m d = u.length)
    (left : (a++l).length = blockWidthFor q m d)
    (right : (a++r).length = blockWidthFor q m d)
    (k : a.length = stageBits q (stageCap q d) m (atStage d (before q m d i u))) :
    votedWitness q m d g (u++((a++l)++z)) = votedWitness q m d g (u++((a++r)++z)) := by
  have v := (swapPadding q m d i j _ rfl u a l r z h left right k).right
  rw [← capEq] at v
  exact congrArg (fun x => extract (atStage d x) g) v
#print axioms sameChoice
#print axioms swapPadding
#print axioms witnessPadding
end SatReview.Gen.Hist.VM.Schedule
