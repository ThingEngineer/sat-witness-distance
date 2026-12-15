import SeriesLoop
namespace SatReview.Gen.Hist.VM.Series
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def measure (a : JobH) (g f : Bits) (r : Bank) :=
  Flow.mass (input a g f r) + (full a g).length

theorem covered (a : JobH) (g f : Bits) (r : Bank) : Cover a g f r (measure a g f r) := by
  let p := input a g f r
  have k : Flow.mass p ≤ measure a g f r := Nat.le_add_right _ _
  have cellAt (x : Bits) (hx : x ∈ p) : x.length ≤ measure a g f r :=
    Nat.le_trans (Flow.field hx) k
  have w : (Roster.ticks a.n).length ≤ measure a g f r := by
    apply cellAt
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have t : (traceH a g a.maps.length).length ≤ measure a g f r := by
    rw [traceH,lastLog]
    exact Nat.le_add_left _ _
  have z : (VM.pack r).length ≤ Flow.mass p :=
    packedTail (arena (input a g f [])) r
  refine ⟨t,cellAt _ ?_,Nat.le_trans (Nat.le_of_eq (markersLen a.n [false]).symm) w,
    cellAt _ ?_,cellAt _ ?_,Nat.le_trans z k⟩
  all_goals
    repeat first | exact List.Mem.head _ | apply List.Mem.tail

def keyCost : Budget K := lin 2 1
def boundCost : Budget bound :=
  together (together Budget.size keyCost)
    (together (((together ((Budget.fixed 2).mul keyCost) (Budget.fixed 1))).mul Budget.size)
      (Budget.fixed 1))
def spaceCost : Budget space :=
  together ((together ((Budget.fixed 2).mul boundCost) (Budget.fixed 1)).mul (Budget.fixed 34))
    Budget.size
def feeH (L : Nat) := applyBudget (Forge.price (code L)) spaceCost

theorem outputTime {n L : Nat} {a : JobH} {g : Bits} {f : CNF n} (h : Valid a g f L)
    (r : Bank) :
    Runs (code L).code (arena (input a g (putCNF f []) r))
      ((feeH L).clock.bound (measure a g (putCNF f []) r)) (arena (output a g (putCNF f []) r)) := by
  let s := measure a g (putCNF f []) r
  exact (generate h (covered a g (putCNF f []) r)).sound.grow
    (Nat.le_trans ((code L).paid.covers (space s)) ((feeH L).covers s))
#print axioms covered
#print axioms outputTime
end SatReview.Gen.Hist.VM.Series
