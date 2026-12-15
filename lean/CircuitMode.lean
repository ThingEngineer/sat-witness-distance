import CircuitAdd
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
inductive Mode where
  | row
  | digit
  | vote
def tag : Mode → Bits → Bits
  | .row,g => false::g
  | .digit,g => true::false::g
  | .vote,g => true::true::g
def effect (k j : Bits) (es : Entries) (b : Bits) (x y z p : Bool) : Mode → Entries × Bits
  | .row => (Circuit.force x y p k es,b)
  | .digit => (Circuit.write k (Circuit.bridge x b) es,b.drop 1)
  | .vote => (Circuit.write j (maj x y z) es,b)
def emitRow (x y p : Bool) := if x || y then pass else store 1 p
def emitBit (x : Bool) := Forge.fork 8 (fun t => store 1 (!xor2 x t))
def dispatch (x y z p : Bool) := Forge.fork 7 (fun f =>
  if f then Forge.fork 7 (fun t => if t then store 2 (maj x y z) else emitBit x)
  else Circuit.emitRow x y p)
theorem bitOk {d : Nat} (k j : Bits) (es : Entries) (g b : Bits) (x : Bool)
    (r : Bank) (l : k.length ≤ d) :
    Good d (emitBit x) (rest k j es g b r)
      (rest k j (Circuit.write k (Circuit.bridge x b) es) g (b.drop 1) r) := by
  let t := [[],k,j,[],[],[],Ledger.tape es,g]
  let w := []::[]::[]::r
  cases b with
  | nil =>
    exact Start.chooseEmpty t w (fun y => store 1 (!xor2 x y))
      (add1 k j es g [] (!xor2 x false) r l)
  | cons y b =>
    exact chooseBit t b w y (fun z => store 1 (!xor2 x z))
      (add1 k j es g b (!xor2 x y) r l)
#print axioms bitOk
end SatReview.Gen.Hist.VM.Circuit
