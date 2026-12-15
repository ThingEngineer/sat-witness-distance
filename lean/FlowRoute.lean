import FlowrelocateB
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def setup := join retain (join scale (join relocateA relocateB))

def arranged (g i z o x m b t u v j : Bits) (r : Bank) :=
  g::i::[]::[]::z::o::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::x::m::b::[]::[]::
  t::u::v::j::x::r

theorem setupOk (q j : Nat) (ys : List Nat) (g i z o x m : Bits) (r : Bank) :
    Executes setup (retainInput (Forge.binary q) (Mask.table ys) (Roster.ticks j) g i z o x m r)
      (arranged g i z o x m (Forge.binary ys.length) (Forge.binary (q*2^j))
        (Forge.binary (q*ys.length)) (Mask.table ys) (Roster.ticks j) r) := by
  let v := Mask.table ys
  let h := Roster.ticks j
  let b := Forge.binary ys.length
  let t := Forge.binary (q*2^j)
  let u := Forge.binary (q*ys.length)
  have a := retainOk (Forge.binary q) v h g i z o x m r
  have c := scaleRuns q j ys (g::i::z::o::[]::[]::[]::x::m::[]::[]::[]::[]::[]::[]::h::x::r)
  have l := relocateAOk t u (tally ys.length) b v g i z o x m h r
  have k := relocateBOk g i z o x m b t u v h r
  exact link a (link c (link l k))
#print axioms setupOk
end SatReview.Gen.Hist.VM.Flow
