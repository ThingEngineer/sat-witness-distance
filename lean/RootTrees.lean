import RootWords
namespace SatReview.Gen.Hist
open Names
theorem rootEmit (x y z : Aux) : rooted (emitA x y z) := rootStatic (fun _ => rfl)
theorem rootPair (x y z : Aux) : rooted (majPair x y z) := rootStatic (fun _ => rfl)
theorem rootLink (x : Wire) (z : Aux) : rooted (link x z) := rootStatic (fun _ => rfl)

theorem rootMajority (x y z : Aux) : rooted (majority x y z false) := by
  intro i j le lt
  cases Nat.le_antisymm le (Nat.le_of_lt_succ lt)
  exact seedLeft _ (directSeed (liftA (aux i)))

theorem rootCouple (s : Bool) (x y : Aux) : rooted (couple s x y) := by
  unfold couple
  apply rootSeq (rootMajority _ _ _)
  intro z
  cases s <;> exact rootStatic (fun _ => rfl)

theorem rootLevel (s : Bool) : ∀ xs : Signals, rooted (level s xs)
  | [] => rootDone _
  | [x] => rootDone _
  | x::y::xs => by
    rw [level]
    apply rootSeq (rootCouple s x y)
    intro z
    apply rootSeq (rootLevel s xs)
    exact fun _ => rootDone _

theorem rootTree (r : Nat) (s : Bool) (xs : Signals) : rooted (tree r s xs) := by
  unfold tree
  apply rootSeq
  · apply rootReset
    apply rootSteps
    exact fun _ => rootLevel s
  · exact fun _ => rootDone _

theorem rootColumn (r : Nat) (xs : Signals) (f : Nat → Nat) (j : Nat) :
    rooted (column r xs f j) := rootTree _ _ _

theorem rootSelection (r : Nat) (data : List Nat) : rooted (selection r data) := by
  unfold selection
  apply rootSeq
  · apply rootEach
    exact fun _ => rootSpecial
  intro a
  apply rootSeq (rootTree _ _ _)
  intro v0
  apply rootSeq (rootEmit _ _ _)
  intro _
  apply rootSeq (rootEmit _ _ _)
  intro _
  exact by
    apply rootSeq
    · apply rootEach
      exact rootColumn _ _ _
    intro b
    apply rootSeq
    · apply rootEach
      exact rootColumn _ _ _
    exact fun _ => rootDone _

theorem rootData (z : Aux) : rooted (dataBit z) := by
  unfold dataBit
  apply rootSeq (rootLabel)
  intro v0
  apply rootSeq (rootLink _ _)
  intro _
  exact rootDone _

theorem rootLookup (p : Constants) (r : Nat) (x : Bus) (data : List Nat) :
    rooted (lookup p r x data) := by
  unfold lookup
  apply rootAfter (rootSelection _ _)
  intro io
  apply rootSeq
  · apply rootSteps
    intro j a
    apply rootSeq (rootLink _ _)
    intro _
    apply rootSeq (rootData _)
    exact fun _ => rootDone _
  · exact fun _ => rootDone _

theorem rootRestore (p : Constants) (w r : Nat) (m : MapData) (x : Bus) :
    rooted (restore p w r m x) := by
  unfold restore
  dsimp only
  apply rootSeq (rootDivide _ _ _ _)
  intro v0
  apply rootSeq (rootLookup _ _ _ _)
  intro _
  exact rootTail _ _ _ _ _ _

theorem rootHistory (p : Constants) (w r : Nat) (ms : List MapData) (x : Bus) :
    rooted (history p w r ms x) := by
  unfold history
  apply rootSteps
  exact fun _ _ => rootRestore _ _ _ _ _
#print axioms rootEmit
#print axioms rootPair
#print axioms rootLink
#print axioms rootMajority
#print axioms rootCouple
#print axioms rootLevel
#print axioms rootTree
#print axioms rootColumn
#print axioms rootSelection
#print axioms rootData
#print axioms rootLookup
#print axioms rootRestore
#print axioms rootHistory
end SatReview.Gen.Hist
