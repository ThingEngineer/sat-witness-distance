import TensorSafe
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def PushCode := spill 18 12 ;; wipe 18 ;; put 11 true
def Push : Flow.Piece := ⟨PushCode.code,Forge.price PushCode⟩
def PushInput (g i z k c t n h s o : Bits) (r : Bank) :=
  g::i::[]::[]::z::[]::[]::k::c::t::n::h::s::[]::[]::[]::[]::[]::o::r
theorem PushOk (g i z k c t n h s o : Bits) (r : Bank) :
    Executes Push (PushInput g i z k c t n h s o r)
      (g::i::[]::[]::z::[]::[]::k::c::t::n::(true::h)::packetWord (o) (s)::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := PushInput g i z k c t n h s o r
  let d := Flow.mass bank0
  have leno : o.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=PushCode)
  have h0 := saveAt (i:=18) (j:=12) (F:=fun U V => g::i::[]::[]::z::[]::[]::k::c::t::n::h::V::[]::[]::[]::[]::[]::U::r)
    ⟨fun V => ⟨[g,i,[],[],z,[],[],k,c,t,n,h,V,[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[],[],z,[],[],k,c,t,n,h],[]::[]::[]::[]::[]::U::r,rfl,fun _ => rfl⟩⟩ (o) (s) (leno)
  have h1 := clearAt [g,i,[],[],z,[],[],k,c,t,n,h,packetWord (o) (s),[],[],[],[],[]] (o) (r) (leno)
  have h2 := write d [g,i,[],[],z,[],[],k,c,t,n] (h) (packetWord (o) (s)::[]::[]::[]::[]::[]::[]::r) true
  exact h0.next (h1.next (h2))
#print axioms PushOk
end SatReview.Gen.Hist.VM.Cascade
