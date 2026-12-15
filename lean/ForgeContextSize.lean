import ForgeSourceSize
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem packPlus (x y : Bank) : (pack (x++y)).length = (pack x).length+(pack y).length := by
  induction x with
  | nil => exact (Nat.zero_add _).symm
  | cons a x ih =>
    rw [List.cons_append,frameCost,frameCost,ih]
    exact (Nat.add_assoc _ _ _).symm

theorem blankSize (h : Head) (t : Nat) (s : Bits) (r : Bank) :
    let k := (pack (Query.initial h t s blank [] r)).length
    (pack (context h t s)).length ≤ k ∧ (pack r).length ≤ k := by
  let x := context h t s
  let y := waiting blank [] r
  have u := packPlus x y
  have l : (pack r).length ≤ (pack y).length :=
    packedTail [[],[],[],[],[],[],[],[],[],[]] r
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq u.symm),
    Nat.le_trans l (packedTail x y)⟩

def entryFee (q : Chance) (m : Program) :=
  together Budget.size (clockBudget (sourceFee q m).clock)

theorem entryBound {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (x j z s : Bits) (t : Nat) (r : Bank) :
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let a := atStage (instanceAt q g) v
    (pack (incoming h t s a r)).length ≤
      (entryFee q m).clock.bound (pack (Query.initial h t s blank [] r)).length := by
  let h : Head := ⟨x,putCNF g [],z,j⟩
  have u := blankSize h t s r
  have e := sourcePaid g q m v sh r (inputBound h t s blank [] r) u.right
  dsimp only
  rw [incoming,packPlus]
  exact Nat.le_trans (Nat.add_le_add u.left e) ((entryFee q m).covers _)
#print axioms packPlus
#print axioms blankSize
#print axioms entryBound
end SatReview.Gen.Hist.VM.Forge
