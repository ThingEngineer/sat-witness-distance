import DividerPairLoop
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def lower := put 14 false ;; put 15 false ;; put 14 true ;; put 15 true
theorem lowerOk (d : Nat) (g i z o u x y q s m b : Bits) (r : Bank) :
    Good d lower (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::x::y::q::s::m::b::[]::r) (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::u::[]::[]::(true::(false::x))::(true::(false::y))::q::s::m::b::[]::r) := by
  have h0 := write d [g,i,[],[],z,o,[],[],[],[],[],u,[],[]] (x) (y::q::s::m::b::[]::r) false
  have h1 := write d [g,i,[],[],z,o,[],[],[],[],[],u,[],[],(false::x)] (y) (q::s::m::b::[]::r) false
  have h2 := write d [g,i,[],[],z,o,[],[],[],[],[],u,[],[]] ((false::x)) ((false::y)::q::s::m::b::[]::r) true
  have h3 := write d [g,i,[],[],z,o,[],[],[],[],[],u,[],[],(true::(false::x))] ((false::y)) (q::s::m::b::[]::r) true
  exact h0.next (h1.next (h2.next (h3)))
#print axioms lowerOk
end SatReview.Gen.Hist.VM.Divider
