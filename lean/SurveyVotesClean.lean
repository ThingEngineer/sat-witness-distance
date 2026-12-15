import SurveyVotesLoad
namespace SatReview.Gen.Hist.VM.SurveyVotes
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CleanCode := wipe 4 ;; wipe 12 ;; wipe 13 ;; spill 17 2 ;; wipe 17 ;; fetch 2 0
def Clean : Flow.Piece := ⟨CleanCode.code,Forge.price CleanCode⟩
def CleanInput (p m w n t l y g o z : Bits) (r : Bank) :=
  []::[]::[]::[]::p::m::[]::[]::[]::[]::w::n::t::l::[]::[]::[]::y::g::o::z::r
theorem CleanOk (p m w n t l y g o z : Bits) (r : Bank) :
    Executes Clean (CleanInput p m w n t l y g o z r)
      (y::[]::[]::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::z::r) := by
  let bank0 := CleanInput p m w n t l y g o z r
  let d := Flow.mass bank0
  have lenp : p.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenl : l.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CleanCode)
  have h0 := clearAt [[],[],[],[]] (p) (m::[]::[]::[]::[]::w::n::t::l::[]::[]::[]::y::g::o::z::r) (lenp)
  have h1 := clearAt [[],[],[],[],[],m,[],[],[],[],w,n] (t) (l::[]::[]::[]::y::g::o::z::r) (lent)
  have h2 := clearAt [[],[],[],[],[],m,[],[],[],[],w,n,[]] (l) ([]::[]::[]::y::g::o::z::r) (lenl)
  have h3 := saveAt (i:=17) (j:=2) (F:=fun U V => []::[]::V::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::U::g::o::z::r)
    ⟨fun V => ⟨[[],[],V,[],[],m,[],[],[],[],w,n,[],[],[],[],[]],g::o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::U::g::o::z::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  have h4 := clearAt [[],[],packetWord (y) ([]),[],[],m,[],[],[],[],w,n,[],[],[],[],[]] (y) (g::o::z::r) (leny)
  have h5 := fetchAt (i:=2) (j:=0) (F:=fun U V => V::[]::U::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::z::r)
    ⟨fun V => ⟨[V,[]],[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::z::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],[]::U::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::z::r,rfl,fun _ => rfl⟩⟩ (y) ([]) (leny)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5)))))
#print axioms CleanOk
end SatReview.Gen.Hist.VM.SurveyVotes
