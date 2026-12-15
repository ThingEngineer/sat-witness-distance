import ForgeBucket
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n : Nat}
def numbered : Group n → Nat → Prop
  | [],_ => True
  | x::xs,i => x.val = i ∧ numbered xs (i+1)

theorem numberPositions (k : Nat) (l : k ≤ n) (t : Group n) (h : numbered t k) :
    numbered (indices n k l t) 0 := by
  induction k generalizing t with
  | zero => exact h
  | succ k ih =>
    exact ih (Nat.le_of_succ_le l) (⟨k,l⟩::t) ⟨rfl,h⟩

def inOrder : List (Entry n) → Nat → Prop
  | [],_ => True
  | x::xs,i => x.snd.val = i ∧ inOrder xs (i+1)

theorem orderZip (xs : Bus) (ys : Group n) (i : Nat) (h : numbered ys i) :
    inOrder (xs.zip ys) i := by
  induction xs generalizing ys i with
  | nil => exact True.intro
  | cons x xs ih =>
    cases ys with
    | nil => exact True.intro
    | cons y ys => exact ⟨h.left,ih ys _ h.right⟩

theorem entryOrder (xs : Bus) : inOrder (entries xs) 0 :=
  orderZip xs _ 0 (numberPositions _ (Nat.le_refl xs.length) [] True.intro)

theorem zipCount (xs : Bus) (ys : Group n) (l : xs.length = ys.length) :
    (xs.zip ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => cases l
    | cons y ys => exact congrArg Nat.succ (ih ys (Nat.succ.inj l))

theorem entryCount (xs : Bus) : (entries xs).length = xs.length :=
  zipCount xs _ (indicesLength _ (Nat.le_refl _) []).symm
#print axioms numberPositions
#print axioms orderZip
#print axioms entryOrder
#print axioms zipCount
#print axioms entryCount
end SatReview.Gen.Hist.VM.Forge
