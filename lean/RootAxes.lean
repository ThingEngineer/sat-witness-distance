import RootTrees
namespace SatReview.Gen.Hist
open Names
theorem thirdTwice (k : Nat) (a b : Row) (xs : Rows)
    (ha : key a.z = k) (hb : key b.z = k) : 4 ≤ bill (byKey k) (a::b::xs) := by
  have u (r : Row) (h : key r.z = k) :
      2 ≤ 2*(byKey k r.x + byKey k r.y + byKey k r.z) := by
    have e : byKey k r.z = 1 := by rw [byKey,h,yesHit]
    rw [e]
    exact Nat.mul_le_mul_left 2 (Nat.le_add_left 1 _)
  rw [billStep,billStep,← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add (u a ha) (u b hb)) (Nat.le_add_right _ _)

theorem rootTerminal (x y : Aux) : rooted (majority x y root true) := by
  intro i j le lt
  cases Nat.le_antisymm le (Nat.le_of_lt_succ lt)
  let z := liftA (aux i)
  refine ⟨z,rfl,?_,_,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),
    Or.inr (Or.inr rfl),Or.inr (Or.inl rfl)⟩
  apply thirdTwice <;> rfl

theorem rootIndicator (xs : Signals) : rooted (indicator xs) := by
  cases xs with
  | nil => exact rootDone _
  | cons x xs =>
    have step : ∀ (a : Build Aux 0), rooted a →
        rooted (xs.foldl (fun acc y => seqB acc fun z => majority z y (inv root)) a) := by
      induction xs with
      | nil => exact fun _ h => h
      | cons y ys ih =>
        intro a h
        rw [List.foldl]
        apply ih
        apply rootSeq h
        exact fun _ => rootMajority _ _ _
    exact step _ (rootDone x)

theorem rootWrite (xs : Signals) (i : Aux) (row : List Bool) : rooted (writeRow xs i row) := by
  unfold writeRow
  apply rootFor
  exact fun _ => rootStatic (fun _ => rfl)

theorem rootFixed (xs : Signals) (b : Block) : rooted (fixedTable xs b) := by
  unfold fixedTable
  apply rootSeq
  · apply rootEach
    exact fun _ => rootSpecial
  intro o
  apply rootSeq
  · apply rootFor
    intro x
    apply rootSeq (rootIndicator _)
    exact fun _ => rootWrite _ _ _
  · exact fun _ => rootDone _

theorem rootTimes (x y : Aux) : rooted (timesRel x y) := by
  unfold timesRel
  apply rootSeq (rootMajority _ _ _)
  intro v0
  apply rootSeq (rootMajority _ _ _)
  intro v1
  apply rootSeq (rootMajority _ _ _)
  intro v2
  exact rootMajority _ _ _

theorem rootPairs {f : Aux → Aux → Build Aux 0} {xs ys : Signals}
    (h : ∀ x y, rooted (f x y)) : rooted (pairsOf f xs ys) := by
  unfold pairsOf
  apply rootSeq
  · apply rootEach
    intro x
    apply rootEach
    exact h x
  · exact fun _ => rootDone _

theorem rootAxis (xs : Signals) (a : Axis) : rooted (axisRun xs a) := by
  induction a generalizing xs with
  | nil => exact rootDone _
  | cons b bs ih =>
    rw [axisRun]
    apply rootSeq (rootFixed _ _)
    intro y
    cases e : bs.isEmpty with
    | true => rw [if_pos rfl]; exact rootDone _
    | false =>
      rw [if_neg (by decide : ¬ false = true)]
      apply rootSeq (ih _)
      intro z
      apply rootPairs
      exact rootTimes

theorem rootOutputs (xs : Signals) (a : Pairs) : rooted (terminals xs a) := by
  induction a generalizing xs with
  | nil => exact rootDone _
  | cons p ps ih =>
    cases p with
    | mk a b =>
      rw [terminals]
      apply rootSeq (rootAxis _ _)
      intro x
      apply rootSeq (rootAxis _ _)
      intro y
      apply rootSeq
      · apply rootPairs
        exact rootTerminal
      intro z
      apply rootSeq (ih _)
      exact fun _ => rootDone _

theorem rootConvert (x : Wire) : rooted (convert x) := by
  unfold convert
  apply rootAfter rootSpecial
  intro z
  apply rootSeq (rootLink _ _)
  exact fun _ => rootDone _

theorem rootScoring (xs : Bus) (r : Nat) (ps : Pairs) : rooted (scoring xs r ps) := by
  unfold scoring
  apply rootSeq
  · apply rootSteps
    intro j b
    apply rootSeq (rootConvert _)
    exact fun _ => rootDone _
  · exact fun _ => rootOutputs _ _
#print axioms thirdTwice
#print axioms rootTerminal
#print axioms rootIndicator
#print axioms rootWrite
#print axioms rootFixed
#print axioms rootTimes
#print axioms rootPairs
#print axioms rootAxis
#print axioms rootOutputs
#print axioms rootConvert
#print axioms rootScoring
end SatReview.Gen.Hist
