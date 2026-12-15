import BypassSpec
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def make (a : Job) (w : Nat) := plus a.z w a.xs (number a.z w a.v) a.sub a.i
def logSum (a : Job) (w : Nat) := (plusLog a.z w a.xs (number a.z w a.v) a.sub a.i).gates

theorem fixSum (a : Job) {w : Nat} (h : a.w = w) :
    a.circuit.next = (make a w).next ∧ a.circuit.value = (make a w).value ∧
    a.records = logSum a w := by
  cases h
  exact ⟨rfl,rfl,rfl⟩

def fixedPick (a : Request) : Pick :=
  let z := make (add a) (widthB a)
  ⟨consts a.e,z.next,(diff a).circuit.value.snd,z.value.fst,a.body⟩

theorem pickEq (a : Request) : pick a = fixedPick a := by
  have u := fixSum (add a) (addWidth a)
  rw [pick,u.left,u.right.left]
  rfl

theorem matchesCircuit (a : Request) :
    (pick a).circuit.next = (circuitB a).next ∧
    (pick a).circuit.value = (circuitB a).value ∧
    traceB a = (tailLog (consts a.e) (widthB a) a.qb a.qt a.rank a.body a.i).gates := by
  have u := fixSum (add a) (addWidth a)
  rw [traceB,u.right.right,Pick.circuit,Pick.records,pickWidth,pickEq]
  exact ⟨rfl,rfl,rfl⟩

theorem nextKey (a : Request) : (pick a).circuit.next = a.i + 13*widthB a := by
  rw [Pick.indexEq,Pick.keyAt,pickWidth,secondKey,Nat.add_assoc,← Rank.addProduct]
#print axioms fixSum
#print axioms pickEq
#print axioms matchesCircuit
#print axioms nextKey
end SatReview.Gen.Hist.VM.Bypass
