import RebuildSetupB
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def SetupCCode := Start.twin 25 14 ;; Start.twin 25 19 ;; put 14 true ;; put 19 true
def SetupC : Flow.Piece := ⟨SetupCCode.code,Forge.price SetupCCode⟩
def SetupCInput (g i z o u x t body m j : Bits) (r : Bank) :=
  g::i::[]::[]::z::o::[]::[]::[]::[]::u::x::[]::[]::[]::[]::[]::t::body::[]::[]::[]::[]::[]::[]::m::[]::j::r
theorem SetupCOk (g i z o u x t body m j : Bits) (r : Bank) :
    Executes SetupC (SetupCInput g i z o u x t body m j r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::u::x::[]::[]::(true::m)::[]::[]::t::body::(true::m)::[]::[]::[]::[]::[]::m::[]::j::r) := by
  let bank0 := SetupCInput g i z o u x t body m j r
  let d := Flow.mass bank0
  have lenm : m.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=SetupCCode)
  have h0 := twinOk (i:=24) (j:=13) (F:=fun U V => i::[]::[]::z::o::[]::[]::[]::[]::u::x::[]::[]::V::[]::[]::t::body::[]::[]::[]::[]::[]::[]::U::[]::j::r)
    ⟨fun V => ⟨[i,[],[],z,o,[],[],[],[],u,x,[],[],V,[],[],t,body,[],[],[],[],[],[]],[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],z,o,[],[],[],[],u,x,[],[]],[]::[]::t::body::[]::[]::[]::[]::[]::[]::U::[]::j::r,rfl,fun _ => rfl⟩⟩
    (m) (g) (lenm)
  have h1 := twinOk (i:=24) (j:=18) (F:=fun U V => i::[]::[]::z::o::[]::[]::[]::[]::u::x::[]::[]::m::[]::[]::t::body::V::[]::[]::[]::[]::[]::U::[]::j::r)
    ⟨fun V => ⟨[i,[],[],z,o,[],[],[],[],u,x,[],[],m,[],[],t,body,V,[],[],[],[],[]],[]::j::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],z,o,[],[],[],[],u,x,[],[],m,[],[],t,body],[]::[]::[]::[]::[]::U::[]::j::r,rfl,fun _ => rfl⟩⟩
    (m) (g) (lenm)
  have h2 := write d [g,i,[],[],z,o,[],[],[],[],u,x,[],[]] (m) ([]::[]::t::body::m::[]::[]::[]::[]::[]::m::[]::j::r) true
  have h3 := write d [g,i,[],[],z,o,[],[],[],[],u,x,[],[],(true::m),[],[],t,body] (m) ([]::[]::[]::[]::[]::m::[]::j::r) true
  exact h0.next (h1.next (h2.next (h3)))
#print axioms SetupCOk
end SatReview.Gen.Hist.VM.Rebuild
