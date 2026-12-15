import PollJudge
namespace SatReview.Gen.Hist.VM.Poll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CopyCode := Start.twin 10 6 ;; Start.twin 11 7 ;; put 8 false ;; put 9 true
def Copy : Flow.Piece := ⟨CopyCode.code,Forge.price CopyCode⟩
def CopyInput (p m w k : Bits) (r : Bank) :=
  []::[]::[]::[]::p::m::[]::[]::[]::[]::w::k::r
theorem CopyOk (p m w k : Bits) (r : Bank) :
    Executes Copy (CopyInput p m w k r)
      ([]::[]::[]::[]::p::m::w::k::(false::[])::(true::[])::w::k::r) := by
  let bank0 := CopyInput p m w k r
  let d := Flow.mass bank0
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenk : k.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CopyCode)
  have h0 := twinOk (i:=9) (j:=5) (F:=fun U V => []::[]::[]::p::m::V::[]::[]::[]::U::k::r)
    ⟨fun V => ⟨[[],[],[],p,m,V,[],[],[]],k::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],p,m],[]::[]::[]::U::k::r,rfl,fun _ => rfl⟩⟩
    (w) ([]) (lenw)
  have h1 := twinOk (i:=10) (j:=6) (F:=fun U V => []::[]::[]::p::m::w::V::[]::[]::w::U::r)
    ⟨fun V => ⟨[[],[],[],p,m,w,V,[],[],w],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],[],p,m,w],[]::[]::w::U::r,rfl,fun _ => rfl⟩⟩
    (k) ([]) (lenk)
  have h2 := write d [[],[],[],[],p,m,w,k] ([]) ([]::w::k::r) false
  have h3 := write d [[],[],[],[],p,m,w,k,(false::[])] ([]) (w::k::r) true
  exact h0.next (h1.next (h2.next (h3)))
#print axioms CopyOk
end SatReview.Gen.Hist.VM.Poll
