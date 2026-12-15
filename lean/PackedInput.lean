import PackedRecovery
namespace SatReview.Gen.Hist
open Names
-- Generate a physical multi-pair instance directly from the source.
def copyPairs (x y : Axis) : Nat → Pairs
  | 0 => []
  | n+1 => (x,y)::copyPairs x y n

def packedLength (x y : Axis) (n : Nat) := (bitsUsed x + bitsUsed y)*n+1

def packedInput {e : Nat} (g : CNF (e+1)) (x y : Axis) (n : Nat) : Input :=
  input g (packedLength x y n) (2^(e+1)) [] (copyPairs x y n)

variable {x y : Axis} {e n L : Nat} {g : CNF (e+1)}

theorem copyShape (x y : Axis) (n : Nat) :
    (copyPairs x y n).length = n ∧ equalWidths (bitsUsed x + bitsUsed y) (copyPairs x y n) ∧
    (completeAxis x → completeAxis y → completePairs (copyPairs x y n)) := by
  induction n with
  | zero => exact ⟨rfl,True.intro,fun _ _ => True.intro⟩
  | succ n ih =>
    exact ⟨congrArg Nat.succ ih.left,⟨rfl,ih.right.left⟩,
      fun a b => ⟨⟨a,b⟩,ih.right.right a b⟩⟩

theorem copyMembers {x' y' : Axis} (h : (x',y') ∈ copyPairs x y n) : x' = x ∧ y' = y := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [copyPairs] at h
    cases h with
    | head => exact ⟨rfl,rfl⟩
    | tail _ h => exact ih h

theorem packedLegal (h : Width g) (fit : packedLength x y n ≤ e+1) :
    Legal (packedInput g x y n) g :=
  ⟨rfl,h,Nat.lt_of_le_of_lt fit (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)),Chain.start _⟩

theorem packing (g : CNF (e+1)) (a : completeAxis x) (b : completeAxis y)
    (u : 0 < n) (fit : packedLength x y n ≤ e+1) :
    PackedPairs (packedInput g x y n) (bitsUsed x + bitsUsed y) := by
  have h := copyShape x y n
  have v : needs (copyPairs x y n) = packedLength x y n-1 := by
    rw [totalBits h.right.left,h.left,packedLength,Nat.add_comm _ 1,Rank.subtractPrefix]
  exact ⟨⟨⟨h.right.right a b,Nat.le_of_eq v⟩,Nat.zero_lt_succ _,fit⟩,h.right.left,v,
    Nat.lt_of_lt_of_eq u h.left.symm⟩

theorem generatedSum (g : CNF (e+1)) (a : completeAxis x) (b : completeAxis y)
    (u : 0 < n) (fit : packedLength x y n ≤ e+1) (t : HistoryState) :
    let d := atStage (packedInput g x y n) t
    let p := bitsUsed x + bitsUsed y
    ∀ z j, cachedLoss d z (2*j) + (n-1)*cachedLoss d z 0 =
      sumFirst (fun i => slotScore d z p i (unpackBlocks (2^p) n j i)) n := by
  intro d p z j
  have h := physicalSum (stagePacked (packing g a b u fit) t) z j
  have sz : (atStage (packedInput g x y n) t).axes.length = n := (copyShape x y n).left
  unfold slotCenter at h
  rw [sz,Nat.add_left_comm] at h
  exact Rank.cancelEq h
#print axioms copyShape
#print axioms copyMembers
#print axioms packedLegal
#print axioms packing
#print axioms generatedSum
end SatReview.Gen.Hist
