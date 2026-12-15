import DividerCopyDivisor
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def fillPair := put 14 true ;; put 15 true
theorem pairOnce (d : Nat) (g i z o u x y q s m b v : Bits) (r : Bank) :
    Good d fillPair (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::x::y::q::s::m::b::v::r) (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::(true::x)::(true::y)::q::s::m::b::v::r) := by
  have h0 := write d [g,i,[],[],z,o,[],[],[],[],[],u,[],[]] (x) (y::q::s::m::b::v::r) true
  have h1 := write d [g,i,[],[],z,o,[],[],[],[],[],u,[],[],(true::x)] (y) (q::s::m::b::v::r) true
  exact h0.next (h1)
#print axioms pairOnce
end SatReview.Gen.Hist.VM.Divider
