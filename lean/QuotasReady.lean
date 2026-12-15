import QuotasMove
namespace SatReview.Gen.Hist.VM.Quotas
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ReadyCode := Start.twin 2 4 ;; put 12 false
def Ready : Flow.Piece := ⟨ReadyCode.code,Forge.price ReadyCode⟩
def ReadyInput (x y t j a s w n m : Bits) (r : Bank) :=
  x::y::t::j::[]::[]::[]::a::s::w::n::m::[]::r
theorem ReadyOk (x y t j a s w n m : Bits) (r : Bank) :
    Executes Ready (ReadyInput x y t j a s w n m r)
      (x::y::t::j::t::[]::[]::a::s::w::n::m::(false::[])::r) := by
  let bank0 := ReadyInput x y t j a s w n m r
  let d := Flow.mass bank0
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ReadyCode)
  have h0 := twinOk (i:=1) (j:=3) (F:=fun U V => y::U::j::V::[]::[]::a::s::w::n::m::[]::r)
    ⟨fun V => ⟨[y],j::V::[]::[]::a::s::w::n::m::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[y,U,j],[]::[]::a::s::w::n::m::[]::r,rfl,fun _ => rfl⟩⟩
    (t) (x) (lent)
  have h1 := write d [x,y,t,j,t,[],[],a,s,w,n,m] ([]) (r) false
  exact h0.next (h1)
#print axioms ReadyOk
end SatReview.Gen.Hist.VM.Quotas
