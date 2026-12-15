import CircuitLoop
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def fee := applyBudget (Forge.price Circuit.loop) ((Budget.fixed 2).mul Budget.size)
def machine : Piece := ⟨Circuit.loop.code,fee.clock⟩
theorem execute (gs : Gates) (es : Entries) (b : Bits) (r : Bank) :
    Executes machine (desk es (Forward.forward gs [false]) b r)
      (endState (evaluate gs es b) r) := by
  let x := desk es (Forward.forward gs [false]) b r
  let z := Flow.mass x
  have l : (Ledger.tape es).length ≤ z := Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have k : (Forward.forward gs [false]).length ≤ z := Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have t := Nat.add_le_add l k
  rw [show z+z = 2*z from by rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]] at t
  exact (runLoop gs es b r t).sound.grow (Nat.le_trans (Circuit.loop.paid.covers (2*z))
    (fee.covers z))
def seed (x : Bool) : Entries := [([],x)]
def init (g b : Bits) (r : Bank) : Bank :=
  []::[]::[]::[]::[]::[]::[]::g::b::[]::[]::[]::[]::r
def setup (x : Bool) := put 6 false ;; put 6 x ;; put 6 false ;; put 6 true ;; put 12 (!x)
def startCode := Forge.fork 8 setup
def begin : Piece := ⟨startCode.code,Forge.price startCode⟩
theorem initOk (g b : Bits) (x : Bool) (r : Bank) :
    Executes Circuit.begin (Circuit.init g (x::b) r) (desk (seed x) g b ([!x]::r)) := by
  let d := Flow.mass (Circuit.init g (x::b) r)
  let t : Bank := [[],[],[],[],[],[]]
  let w := g::b::[]::[]::[]::[]::r
  apply Flow.charge (p:=startCode)
  apply chooseBit [[],[],[],[],[],[],[],g] b ([]::[]::[]::[]::r) x setup
  exact (Forge.write d t [] w false).next ((Forge.write d t [false] w x).next
    ((Forge.write d t [x,false] w false).next ((Forge.write d t [false,x,false] w true).next
      (Forge.write d [[],[],[],[],[],[],Ledger.tape (seed x),g,b,[],[],[]] [] r (!x)))))
#print axioms execute
#print axioms initOk
end SatReview.Gen.Hist.VM.Circuit
