import StartNames
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def limitBus (e v : Nat) := number (consts e) (widthOf e) v
def opAt (e v : Nat) := adderStep (consts e) (extended e) (limitBus e v) true
def partialSum (e v j : Nat) :=
  steps (opAt e v) ([],(consts e).one) j (e+3)
def partialLog (e v j : Nat) := (stepLog (p:=opAt e v) (x:=([],(consts e).one))
  (n:=j) (fun _ a => seqLog (fullLog _ _ _) (fun p => unitLog (p.fst::a.fst,p.snd))) (e+3)).gates
def comparator (e v : Nat) := plus (consts e) (widthOf e) (extended e) (limitBus e v) true
def comparatorLog (e v : Nat) :=
  (plusLog (consts e) (widthOf e) (extended e) (limitBus e v) true (e+3)).gates

theorem nextInfo (e v j : Nat) :
    (partialSum e v j).next = freshAt e j ∧
    (partialSum e v j).value.snd = carryAt e j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    have z : (partialSum e v (j+1)).next = (partialSum e v j).next+5 := rfl
    have t : (partialSum e v (j+1)).value.snd = plain ((partialSum e v j).next+4) := rfl
    rw [tickNext,z,t,ih.left]
    exact ⟨rfl,rfl⟩

theorem constAt (e v j : Nat) (l : j < widthOf e) :
    (limitBus e v).getD j (consts e).zero = digitWire e v j :=
  rangeGet (constWire (consts e) v) _ _ [] j l

theorem adderTrace (e v j : Nat) (l : j ≤ widthOf e) :
    partialLog e v j = adder e v j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let a := partialSum e v j
    have h : partialLog e v (j+1) = partialLog e v j ++
        (addGates (rankWire e j) ((limitBus e v).getD j (consts e).zero)
          a.value.snd a.next ++ ([] : Gates)) := rfl
    have b := nextInfo e v j
    rw [h,ih (Nat.le_of_succ_le l),constAt _ _ _ l,b.left,b.right,adder]
    rfl

theorem nilEnd (gs : Gates) : gs ++ [] = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact congrArg (List.cons g) ih

theorem comparatorTrace (e v : Nat) : comparatorLog e v = adder e v (widthOf e) :=
  (nilEnd (partialLog e v (widthOf e))).trans (adderTrace _ _ _ (Nat.le_refl _))
#print axioms nextInfo
#print axioms constAt
#print axioms adderTrace
#print axioms nilEnd
#print axioms comparatorTrace
end SatReview.Gen.Hist.VM.Start
