import EmitTruth
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def branch (p q : Forge.Block) := Forge.fork 0 (fun b => if b then q else p)

variable {d : Nat} {p q : Forge.Block} {v : Args} {f : Bits → Bits} {a : Rows}
theorem left (q : Forge.Block) (s : Issues d p v f a) :
    Issues d (branch p q) v (fun g => false::f g) a :=
  Issues.tag (P:=fun b => if b then q else p) false s

theorem right (p : Forge.Block) (s : Issues d q v f a) :
    Issues d (branch p q) v (fun g => true::f g) a :=
  Issues.tag (P:=fun b => if b then q else p) true s

def gateBits : Gate → Bits → Bits
  | .alloc _, g => false::g
  | .pin _, g => true::false::g
  | .raw _ _ _, g => true::true::false::g
  | .bridge _ _, g => true::true::true::false::g
  | .logic op _ _ _, g => true::true::true::true::false::truthBits op g
  | .maj _ _ _ _ t, g => true::true::true::true::true::t::g

def selectMaj := Forge.fork 0 (fun t => render (majorityLines t))
def selectLogic := branch logicCode selectMaj
def selectLink := branch (render bridgeLines) selectLogic
def selectRaw := branch (lineCode literalRow) selectLink
def selectPin := branch (render pins) selectRaw
def dispatch := branch (lineCode (declareLine .a)) selectPin

theorem majorityOk (x y z : Aux) (i : Nat) (t : Bool) (h : Fits (args (.maj x y z i t)) d) :
    Issues d selectMaj (args (.maj x y z i t)) (fun g => t::g) (rows (.maj x y z i t)) := by
  rw [← majTable]
  exact Issues.tag (P:=fun b => render (majorityLines b)) t (renderOk _ h _)
#print axioms left
#print axioms right
#print axioms majorityOk
end SatReview.Gen.Hist.VM.Emit
