import ReviseReached
namespace SatReview.Gen.Hist.VM.Active
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CopyCode := Start.twin 1 31 ;; Start.twin 2 32
def Copy : Flow.Piece := ⟨CopyCode.code,Forge.price CopyCode⟩
def CopyInput (y t : Bits) (r : Bank) :=
  []::y::t::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem CopyOk (y t : Bits) (r : Bank) :
    Executes Copy (CopyInput y t r)
      ([]::y::t::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::t::r) := by
  let bank0 := CopyInput y t r
  let d := Flow.mass bank0
  have leny : y.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CopyCode)
  have h0 := twinOk (i:=0) (j:=30) (F:=fun U V => U::t::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::r)
    ⟨fun V => ⟨[],t::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U,t,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],[]::r,rfl,fun _ => rfl⟩⟩
    (y) ([]) (leny)
  have h1 := twinOk (i:=1) (j:=31) (F:=fun U V => y::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::V::r)
    ⟨fun V => ⟨[y],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::y::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[y,U,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],y],r,rfl,fun _ => rfl⟩⟩
    (t) ([]) (lent)
  exact h0.next (h1)
#print axioms CopyOk
end SatReview.Gen.Hist.VM.Active
