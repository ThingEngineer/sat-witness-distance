import HarvestLoad
namespace SatReview.Gen.Hist.VM.Harvest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CleanCode := spill 19 2 ;; wipe 19 ;; fetch 2 0 ;; wipe 14 ;; wipe 15 ;; wipe 16 ;; wipe 17 ;; wipe 18
def Clean : Flow.Piece := ⟨CleanCode.code,Forge.price CleanCode⟩
def CleanInput (p k y i z u : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::k::y::i::z::u::[]::r
theorem CleanOk (p k y i z u : Bits) (r : Bank) :
    Executes Clean (CleanInput p k y i z u r)
      (u::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := CleanInput p k y i z u r
  let d := Flow.mass bank0
  have lenu : u.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenp : p.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leni : i.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenz : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CleanCode)
  have h0 := saveAt (i:=19) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::k::y::i::z::U::[]::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],[],[],[],[],[],[],p,k,y,i,z],[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::k::y::i::z::U::[]::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h1 := clearAt [[],[],packetWord (u) ([]),[],[],[],[],[],[],[],[],[],[],[],p,k,y,i,z] (u) ([]::r) (lenu)
  have h2 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::k::y::i::z::[]::[]::r)
    ⟨fun V => ⟨[V,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::k::y::i::z::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::k::y::i::z::[]::[]::r,rfl,fun _ => rfl⟩⟩ (u) ([]) (lenu)
  have h3 := clearAt [u,[],[],[],[],[],[],[],[],[],[],[],[],[]] (p) (k::y::i::z::[]::[]::r) (lenp)
  have h4 := clearAt [u,[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (k) (y::i::z::[]::[]::r) (lenk)
  have h5 := clearAt [u,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (y) (i::z::[]::[]::r) (leny)
  have h6 := clearAt [u,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (i) (z::[]::[]::r) (leni)
  have h7 := clearAt [u,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] (z) ([]::[]::r) (lenz)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7)))))))
#print axioms CleanOk
end SatReview.Gen.Hist.VM.Harvest
