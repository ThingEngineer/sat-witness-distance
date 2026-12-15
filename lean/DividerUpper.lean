import DividerLower
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def upper := put 14 false ;; put 15 false ;; put 15 true
theorem upperOk (d : Nat) (g i z o u x y q s m b : Bits) (r : Bank) :
    Good d upper (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::x::y::q::s::m::b::[]::r) (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::(false::x)::(true::(false::y))::q::s::m::b::[]::r) := by
  have h0 := write d [g,i,[],[],z,o,[],[],[],[],[],u,[],[]] (x) (y::q::s::m::b::[]::r) false
  have h1 := write d [g,i,[],[],z,o,[],[],[],[],[],u,[],[],(false::x)] (y) (q::s::m::b::[]::r) false
  have h2 := write d [g,i,[],[],z,o,[],[],[],[],[],u,[],[],(false::x)] ((false::y)) (q::s::m::b::[]::r) true
  exact h0.next (h1.next (h2))
#print axioms upperOk
end SatReview.Gen.Hist.VM.Divider
