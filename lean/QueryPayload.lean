import QueryCycle
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def blank : RowsIn := ⟨0,0,[]⟩

theorem framePad (f : Bits) (a b : Bank) (d : Nat) (e : (pack a).length = (pack b).length+d) :
    (pack (f::a)).length = (pack (f::b)).length+d := by
  rw [pack,frameLength,pack,frameLength,e,← Nat.add_assoc]

theorem fieldPad (x : Bits) (a b : Bank) (d : Nat) (e : (pack a).length = (pack b).length+2*d) :
    (pack (x::a)).length = (pack ([]::b)).length+2*(x.length+d) := by
  rw [pack,frameLength,pack,frameLength,List.length_nil,Nat.mul_zero,Nat.mul_add,e,
    Nat.add_comm (2*x.length),Nat.add_assoc 1,Nat.add_assoc 1,Nat.add_left_comm (2*x.length)]

theorem payload (a : RowsIn) (r : Bank) :
    (pack (waiting a [] r)).length = (pack (waiting blank [] r)).length + 2*rowMass a := by
  let w : Bank := []::[]::[]::[]::[]::[]::[]::r
  have h := fieldPad (tally a.triples) w w 0 rfl
  rw [tallyLen,Nat.add_zero] at h
  have k := fieldPad (tally a.positions) _ _ _ h
  rw [tallyLen] at k
  have l := fieldPad a.data _ _ _ k
  rw [← Nat.add_assoc] at l
  exact l
#print axioms framePad
#print axioms fieldPad
#print axioms payload
end SatReview.Gen.Hist.VM.Query
