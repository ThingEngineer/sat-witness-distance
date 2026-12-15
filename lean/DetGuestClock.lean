import DetGuestMove
namespace SatReview.Gen.Hist.VM.DetGuest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def capacity := lin 2 (1+(VM.pack (VM.zeros 56)).length)
def charge (p : Piece) := applyBudget p.clock capacity
def guest (p : Piece) := Aff.transducer p.code 56 (DetGuest.charge p).clock
theorem pay {p : Piece} {x y : Bits} {r : Bank}
    (h : Active.RunsOn p (x::VM.zeros 56) (y::r)) (b : Bits) :
    run (guest p) x b = (true,y) := by
  have u : (VM.pack (x::VM.zeros 56)).length ≤ 2*x.length+(1+(VM.pack (VM.zeros 56)).length) := by
    rw [VM.pack,frameLength,Nat.add_assoc]
    exact Nat.le_refl _
  have w := Nat.le_trans (monotoneClock p.clock u) ((DetGuest.charge p).covers _)
  exact Aff.rawResult (P:=p.code) (k:=56) (d:=(DetGuest.charge p).clock) (r:=r) (h.weaken w) b

variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program)
def work := Flow.join enter (Flow.join (DetSeed.full P m) leave)
def machine := guest (work P m)
theorem clocked (g : CNF n) (w : Width g) (coins : Bits) :
    run (machine P m) (putCNF g []) coins = (true,YieldWord.answer P m g) := by
  have u : Active.RunsOn (DetSeed.full P m) (arena (DetSeed.input (putCNF g []) []))
      (arena (YieldWord.out (YieldWord.answer P m g) [])) := DetSeed.solve P g m w []
  exact pay (p:=work P m) (r:=VM.zeros 56)
    (Active.chain (enterOk (putCNF g []) (VM.zeros 51))
      (Active.chain u (leaveOk (YieldWord.answer P m g) (VM.zeros 52)))) coins
#print axioms pay
#print axioms clocked
end SatReview.Gen.Hist.VM.DetGuest
