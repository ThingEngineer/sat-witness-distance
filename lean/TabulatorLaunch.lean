import TabulatorValue
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def LaunchCode := spill 12 2 ;; wipe 12 ;; fetch 2 6 ;; wipe 15 ;; wipe 16 ;; spill 17 2 ;; wipe 17 ;; fetch 2 8 ;; Start.twin 20 3
def Launch : Flow.Piece := ⟨LaunchCode.code,Forge.price LaunchCode⟩
def LaunchInput (m z o t k : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::m::[]::[]::z::o::t::[]::[]::k::r
theorem LaunchOk (m z o t k : Bits) (r : Bank) :
    Executes Launch (LaunchInput m z o t k r)
      ([]::[]::[]::k::[]::[]::m::[]::t::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::k::r) := by
  let bank0 := LaunchInput m z o t k r
  let d := Flow.mass bank0
  have lenm : m.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=LaunchCode)
  have h0 := saveAt (i:=12) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::[]::z::o::t::[]::[]::k::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],[],[],[],[]],[]::[]::z::o::t::[]::[]::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::[]::z::o::t::[]::[]::k::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h1 := clearAt [[],[],packetWord (m) ([]),[],[],[],[],[],[],[],[],[]] (m) ([]::[]::z::o::t::[]::[]::k::r) (lenm)
  have h2 := fetchAt (i:=2) (j:=6) (F:=fun U V => []::[]::U::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::[]::[]::k::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::[]::[]::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[]],[]::[]::[]::[]::[]::[]::[]::[]::z::o::t::[]::[]::k::r,rfl,fun _ => rfl⟩⟩ (m) ([]) (lenm)
  have h3 := clearAt [[],[],[],[],[],[],m,[],[],[],[],[],[],[],[]] (z) (o::t::[]::[]::k::r) (lenz)
  have h4 := clearAt [[],[],[],[],[],[],m,[],[],[],[],[],[],[],[],[]] (o) (t::[]::[]::k::r) (leno)
  have h5 := saveAt (i:=17) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::[]::k::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],m,[],[],[],[],[],[],[],[],[],[]],[]::[]::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::m::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::[]::k::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h6 := clearAt [[],[],packetWord (t) ([]),[],[],[],m,[],[],[],[],[],[],[],[],[],[]] (t) ([]::[]::k::r) (lent)
  have h7 := fetchAt (i:=2) (j:=8) (F:=fun U V => []::[]::U::[]::[]::[]::m::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::k::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::m::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],m,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::k::r,rfl,fun _ => rfl⟩⟩ (t) ([]) (lent)
  have h8 := twinOk (i:=19) (j:=2) (F:=fun U V => []::[]::V::[]::[]::m::[]::t::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[[],[],V,[],[],m,[],t,[],[],[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::m::[]::t::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩
    (k) ([]) (lenk)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8))))))))
#print axioms LaunchOk
end SatReview.Gen.Hist.VM.Tabulator
