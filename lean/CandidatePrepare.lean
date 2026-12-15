import CandidateWord
namespace SatReview.Gen.Hist.VM.Candidate
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def PrepareCode := Start.twin 15 3 ;; Start.twin 16 7
def Prepare : Flow.Piece := ⟨PrepareCode.code,Forge.price PrepareCode⟩
def PrepareInput (x p n y : Bits) (r : Bank) :=
  []::x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::n::y::r
theorem PrepareOk (x p n y : Bits) (r : Bank) :
    Executes Prepare (PrepareInput x p n y r)
      ([]::x::[]::n::[]::[]::[]::y::[]::[]::[]::[]::[]::[]::p::n::y::r) := by
  let bank0 := PrepareInput x p n y r
  let d := Flow.mass bank0
  have lenn : n.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=PrepareCode)
  have h0 := twinOk (i:=14) (j:=2) (F:=fun U V => x::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::U::y::r)
    ⟨fun V => ⟨[x,[],V,[],[],[],[],[],[],[],[],[],[],p],y::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::p::U::y::r,rfl,fun _ => rfl⟩⟩
    (n) ([]) (lenn)
  have h1 := twinOk (i:=15) (j:=6) (F:=fun U V => x::[]::n::[]::[]::[]::V::[]::[]::[]::[]::[]::[]::p::n::U::r)
    ⟨fun V => ⟨[x,[],n,[],[],[],V,[],[],[],[],[],[],p,n],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,[],n,[],[],[]],[]::[]::[]::[]::[]::[]::p::n::U::r,rfl,fun _ => rfl⟩⟩
    (y) ([]) (leny)
  exact h0.next (h1)
#print axioms PrepareOk
end SatReview.Gen.Hist.VM.Candidate
