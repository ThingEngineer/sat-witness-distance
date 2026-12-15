import EmitOwnerMass
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
theorem encodingSize (gs : Gates) (xs : Signals) :
    (encode gs xs).length ≤ 18*(ownerBits (Gen.slots (expand gs) (spares xs))).length+1 := by
  have h : (encode gs xs).length ≤ (ownerBits (spares xs)).length + (tape gs [false]).length :=
    outOver xs _ _
  rw [tapeWeight,← Nat.add_assoc,Nat.add_comm _ (weights gs)] at h
  apply Nat.le_trans h
  apply Nat.succ_le_succ
  apply Nat.le_trans _ (Nat.mul_le_mul_left 18 (slotBound (expand gs) (spares xs)))
  rw [Nat.mul_add]
  exact Nat.add_le_add (ratio gs) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.mul_le_mul_right _ (by decide : 1 ≤ 18)))

theorem sizeAt (d : Input) :
    (encode (gatesFor d) (record d).value).length ≤ 18*(ownerBits (owners d)).length+1 := by
  have e := encodingSize (gatesFor d) (record d).value
  rw [exactRows] at e
  exact e

def bankFee (q : Chance) (m : Program) :=
  together (Budget.fixed 4) (cellFee
    (together ((Budget.fixed 18).mul (clockBudget (sourceFee q m).clock)) (Budget.fixed 1))
    (together (Budget.fixed 13) Budget.size))

theorem bankPaid {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (r : Bank) {s : Nat} (l : (putCNF g []).length ≤ s) (e : (pack r).length ≤ s) :
    (pack (loaded (atStage (instanceAt q g) v) r)).length ≤
      (bankFee q m).clock.bound s := by
  let a := atStage (instanceAt q g) v
  have h := Nat.le_trans (smaller a r) (sourcePaid g q m v sh r l e)
  have b := (bareBounds (Forge.signs (record a).rows) (ownerBits (owners a)) r).right
  have p := Nat.le_trans (sizeAt a) (Nat.succ_le_succ (Nat.mul_le_mul_left 18 (Nat.le_trans b h)))
  rw [loaded,input,packedLength]
  exact Nat.le_trans (Nat.add_le_add_left (cellMono p (Nat.add_le_add_left e 13)) 4)
    ((bankFee q m).covers s)
#print axioms encodingSize
#print axioms sizeAt
#print axioms bankPaid
end SatReview.Gen.Hist.VM.Emit
