import MaskDigit
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
theorem takeFrame {d : Nat} (g i x u v m s h t j y ys : Bits) (r : Bank)
    (hy : y.length ≤ d) :
    Good d (fetch 12 3) (g::i::x::[]::[]::u::v::m::s::h::t::j::packetWord y ys::r) (g::i::x::y::[]::u::v::m::s::h::t::j::ys::r) := by
  have h0 := fetchAt (i:=12) (j:=3) (F:=fun U V => g::i::x::V::[]::u::v::m::s::h::t::j::U::r)
    ⟨fun V => ⟨[g,i,x,V,[],u,v,m,s,h,t,j],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,x],[]::u::v::m::s::h::t::j::U::r,rfl,fun _ => rfl⟩⟩ (y) (ys) (hy)
  exact h0

def field (p : Bool) := if p then fetch 12 3 else put 12 false
def table (ys : List Nat) := putList putNumber ys []
def fieldBank (g i x a u v m s h t j : Bits) (ys : List Nat) (r : Bank) :=
  g::i::x::a::[]::u::v::m::s::h::t::j::table ys::r

theorem readField {d : Nat} (g i x u v m s h t j : Bits) (ys : List Nat) (r : Bank)
    (hy : (Forge.binary (ys.getD 0 0)).length ≤ d) :
    Good d (Forge.fork 12 field) (fieldBank g i x [] u v m s h t j ys r)
      (fieldBank g i x (Forge.binary (ys.getD 0 0)) u v m s h t j (ys.drop 1) r) := by
  let p := [g,i,x,[],[],u,v,m,s,h,t,j]
  cases ys with
  | nil => exact chooseBit p [] r false field (write d p [] r false)
  | cons y ys =>
    exact chooseBit p (putNumber y (table ys)) r true field
      (takeFrame g i x u v m s h t j (Forge.binary y) (table ys) r hy)
#print axioms takeFrame
#print axioms readField
end SatReview.Gen.Hist.VM.Mask
