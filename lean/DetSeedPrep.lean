import DetSeedPadding
namespace SatReview.Gen.Hist.VM.DetSeed
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def PrepCode := wipe 8 ;; wipe 9 ;; wipe 10 ;; spill 12 2 ;; wipe 12 ;; fetch 2 18 ;; Start.twin 17 7
def Prep : Flow.Piece := ⟨PrepCode.code,Forge.price PrepCode⟩
def PrepInput (y s w n j b l g p c k : Bits) (r : Bank) :=
  []::y::[]::[]::[]::[]::[]::[]::s::w::n::j::b::l::g::p::c::k::[]::r
theorem PrepOk (y s w n j b l g p c k : Bits) (r : Bank) :
    Executes Prep (PrepInput y s w n j b l g p c k r)
      ([]::y::[]::[]::[]::[]::[]::k::[]::[]::[]::j::[]::l::g::p::c::k::b::r) := by
  let bank0 := PrepInput y s w n j b l g p c k r
  let d := Flow.mass bank0
  have lens : s.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenb : b.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=PrepCode)
  have h0 := clearAt [[],y,[],[],[],[],[],[]] (s) (w::n::j::b::l::g::p::c::k::[]::r) (lens)
  have h1 := clearAt [[],y,[],[],[],[],[],[],[]] (w) (n::j::b::l::g::p::c::k::[]::r) (lenw)
  have h2 := clearAt [[],y,[],[],[],[],[],[],[],[]] (n) (j::b::l::g::p::c::k::[]::r) (lenn)
  have h3 := saveAt (i:=12) (j:=2) (F:=fun U V => []::y::V::[]::[]::[]::[]::[]::[]::[]::[]::j::U::l::g::p::c::k::[]::r)
    ⟨fun V => ⟨[[],y,V,[],[],[],[],[],[],[],[],j],l::g::p::c::k::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y],[]::[]::[]::[]::[]::[]::[]::[]::j::U::l::g::p::c::k::[]::r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  have h4 := clearAt [[],y,packetWord (b) ([]),[],[],[],[],[],[],[],[],j] (b) (l::g::p::c::k::[]::r) (lenb)
  have h5 := fetchAt (i:=2) (j:=18) (F:=fun U V => []::y::U::[]::[]::[]::[]::[]::[]::[]::[]::j::[]::l::g::p::c::k::V::r)
    ⟨fun V => ⟨[[],y],[]::[]::[]::[]::[]::[]::[]::[]::j::[]::l::g::p::c::k::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],y,U,[],[],[],[],[],[],[],[],j,[],l,g,p,c,k],r,rfl,fun _ => rfl⟩⟩ (b) ([]) (lenb)
  have h6 := twinOk (i:=16) (j:=6) (F:=fun U V => y::[]::[]::[]::[]::[]::V::[]::[]::[]::j::[]::l::g::p::c::U::b::r)
    ⟨fun V => ⟨[y,[],[],[],[],[],V,[],[],[],j,[],l,g,p,c],b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[y,[],[],[],[],[]],[]::[]::[]::j::[]::l::g::p::c::U::b::r,rfl,fun _ => rfl⟩⟩
    (k) ([]) (lenk)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6))))))
#print axioms PrepOk
end SatReview.Gen.Hist.VM.DetSeed
