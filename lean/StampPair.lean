import StampRaw
namespace SatReview.Gen.Hist.VM.Stamp
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem two {d : Nat} (a y : Aux) (g : Bits) (r : Bank)
    (p : (outKey a).length ≤ d) (q : (outKey y).length ≤ d) :
    Good d (Stamp.duo a.pos y.pos) (g::outKey a::outKey y::r)
      (pushGate (.raw a root (inv y)) (pushGate (.raw (inv a) (inv root) y) g)::outKey a::outKey y::r) :=
  (rawOk (inv a) y false g r p q).next (rawOk a (inv y) true _ r p q)
theorem duoOk {d : Nat} (a x : Aux) (b : Bool) (g : Bits) (r : Bank)
    (h : x.pos = true) (p : (outKey a).length ≤ d) (q : (outKey x).length ≤ d) :
    Good d (Stamp.duo a.pos b) (g::outKey a::outKey x::r)
      (tape (gates a x b) g::outKey a::outKey x::r) := by
  cases x with
  | mk j f =>
    cases f with
    | false => cases h
    | true =>
      cases b with
      | false => exact two a ⟨j,false⟩ g r p q
      | true => exact two a ⟨j,true⟩ g r p q
def choose (p : Bool) := Forge.fork 3 (Stamp.duo p)
theorem selectOk {d : Nat} (a x : Aux) (b : Bool) (g s : Bits) (r : Bank)
    (h : x.pos = true) (p : (outKey a).length ≤ d) (q : (outKey x).length ≤ d) :
    Good d (Stamp.choose a.pos) (g::outKey a::outKey x::(b::s)::r)
      (tape (gates a x b) g::outKey a::outKey x::s::r) :=
  chooseBit [g,outKey a,outKey x] s r b (Stamp.duo a.pos) (duoOk a x b g (s::r) h p q)
#print axioms two
#print axioms duoOk
#print axioms selectOk
end SatReview.Gen.Hist.VM.Stamp
