import GrovePair
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem layerFacts (s : Bool) (x y : Aux) (xs : Signals) (i : Nat) :
    let t := level s (x::y::xs) i
    t.value = aux i :: (level s xs (i+1)).value ∧
    t.next = (level s xs (i+1)).next ∧
    (levelLog s (x::y::xs) i).gates =
      (coupleLog s x y i).gates ++ ((levelLog s xs (i+1)).gates ++ []) := by
  cases s <;> exact ⟨rfl,rfl,rfl⟩

theorem layerReady {d i : Nat} (s : Bool) (k : Nat) (xs : Signals)
    (l : xs.length = k+k) (h : K (i+k) ≤ d) :
    let t := level s xs i
    t.next = i+k ∧ t.value.length = k ∧ small d t.value := by
  induction k generalizing xs i with
  | zero =>
    cases xs with
    | nil => exact ⟨rfl,rfl,True.intro⟩
    | cons _ _ => cases l
  | succ k ih =>
    rw [Nat.succ_add,Nat.add_succ] at l
    cases xs with
    | nil => cases l
    | cons x xs =>
      cases xs with
      | nil => cases l
      | cons y xs =>
        have eqn : i+(k+1) = i+1+k := by rw [Nat.succ_add,Nat.add_succ]
        have b := layerFacts s x y xs i
        have hi := Nat.le_trans (kMono (Nat.le_add_right _ _)) h
        rw [eqn] at h
        have u := ih (i:=i+1) xs (Nat.succ.inj (Nat.succ.inj l)) h
        dsimp only at b u ⊢
        rw [b.left,b.right.left,u.left,eqn]
        exact ⟨rfl,congrArg Nat.succ u.right.left,outputShort hi,u.right.right⟩
#print axioms layerFacts
#print axioms layerReady
end SatReview.Gen.Hist.VM.Grove
