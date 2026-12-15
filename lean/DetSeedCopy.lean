import DetSeedPrep
namespace SatReview.Gen.Hist.VM.DetSeed
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CopyCode := spill 12 5 ;; wipe 12 ;; fetch 5 2 ;; Start.twin 1 8 ;; Start.twin 11 7
def Copy : Flow.Piece := ⟨CopyCode.code,Forge.price CopyCode⟩
def CopyInput (y j v l g p c k b : Bits) (r : Bank) :=
  []::y::[]::[]::[]::[]::[]::[]::[]::[]::[]::j::v::l::g::p::c::k::b::r
theorem CopyOk (y j v l g p c k b : Bits) (r : Bank) :
    Executes Copy (CopyInput y j v l g p c k b r)
      ([]::y::v::[]::[]::[]::[]::j::y::[]::[]::j::[]::l::g::p::c::k::b::r) := by
  let bank0 := CopyInput y j v l g p c k b r
  let d := Flow.mass bank0
  have lenv : v.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenj : j.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CopyCode)
  have h0 := saveAt (i:=12) (j:=5) (F:=fun U V => []::y::[]::[]::[]::V::[]::[]::[]::[]::[]::j::U::l::g::p::c::k::b::r)
    ⟨fun V => ⟨[[],y,[],[],[],V,[],[],[],[],[],j],l::g::p::c::k::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,[],[],[]],[]::[]::[]::[]::[]::j::U::l::g::p::c::k::b::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h1 := clearAt [[],y,[],[],[],packetWord (v) ([]),[],[],[],[],[],j] (v) (l::g::p::c::k::b::r) (lenv)
  have h2 := fetchAt (i:=5) (j:=2) (F:=fun U V => []::y::V::[]::[]::U::[]::[]::[]::[]::[]::j::[]::l::g::p::c::k::b::r)
    ⟨fun V => ⟨[[],y,V,[],[]],[]::[]::[]::[]::[]::j::[]::l::g::p::c::k::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y],[]::[]::U::[]::[]::[]::[]::[]::j::[]::l::g::p::c::k::b::r,rfl,fun _ => rfl⟩⟩ (v) ([]) (lenv)
  have h3 := twinOk (i:=0) (j:=7) (F:=fun U V => U::v::[]::[]::[]::[]::[]::V::[]::[]::j::[]::l::g::p::c::k::b::r)
    ⟨fun V => ⟨[],v::[]::[]::[]::[]::[]::V::[]::[]::j::[]::l::g::p::c::k::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,v,[],[],[],[],[]],[]::[]::j::[]::l::g::p::c::k::b::r,rfl,fun _ => rfl⟩⟩
    (y) ([]) (leny)
  have h4 := twinOk (i:=10) (j:=6) (F:=fun U V => y::v::[]::[]::[]::[]::V::y::[]::[]::U::[]::l::g::p::c::k::b::r)
    ⟨fun V => ⟨[y,v,[],[],[],[],V,y,[],[]],[]::l::g::p::c::k::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[y,v,[],[],[],[]],y::[]::[]::U::[]::l::g::p::c::k::b::r,rfl,fun _ => rfl⟩⟩
    (j) ([]) (lenj)
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms CopyOk
end SatReview.Gen.Hist.VM.DetSeed
