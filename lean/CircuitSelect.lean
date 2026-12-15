import CircuitMode
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem dispatchOk {d : Nat} (k j : Bits) (es : Entries) (g b : Bits)
    (x y z p : Bool) (m : Mode) (r : Bank) (l : k.length ≤ d) (h : j.length ≤ d) :
    Good d (Circuit.dispatch x y z p) (rest k j es (tag m g) b r)
      (rest k j (effect k j es b x y z p m).fst g (effect k j es b x y z p m).snd r) := by
  let t := [[],k,j,[],[],[],Ledger.tape es]
  let w := b::[]::[]::[]::r
  let f := fun u : Bool => if u then store 2 (maj x y z) else emitBit x
  let a := fun u : Bool => if u then Forge.fork 7 f else Circuit.emitRow x y p
  cases m with
  | row =>
    apply chooseBit t g w false a
    show Good d (Circuit.emitRow x y p) (rest k j es g b r) (rest k j (Circuit.force x y p k es) g b r)
    unfold Circuit.emitRow Circuit.force
    cases x || y
    · exact add1 k j es g b p r l
    · exact idle _ _
  | digit =>
    exact chooseBit t (false::g) w true a (chooseBit t g w false f (bitOk k j es g b x r l))
  | vote =>
    exact chooseBit t (true::g) w true a (chooseBit t g w true f (add2 k j es g b _ r h))
def polarize (x y z : Bool) := Forge.fork 7 (fun p => Forge.fork 7 (fun q =>
  Forge.fork 7 (fun s => eat 7 ;; Circuit.dispatch (x == p) (y == q) (z == s) s)))
def select := Forge.fork 9 (fun x => Forge.fork 10 (fun y => Forge.fork 11 (polarize x y)))
#print axioms dispatchOk
end SatReview.Gen.Hist.VM.Circuit
