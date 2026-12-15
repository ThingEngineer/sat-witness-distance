import GuardedRead
namespace SatReview.Gen.Hist.VM.Guarded
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ClearCode := wipe 3 ;; wipe 8 ;; wipe 9 ;; wipe 10
def Clear : Flow.Piece := ⟨ClearCode.code,Forge.price ClearCode⟩
def ClearInput (v y t x a b c : Bits) (r : Bank) :=
  v::y::t::x::[]::[]::[]::[]::a::b::c::r
theorem ClearOk (v y t x a b c : Bits) (r : Bank) :
    Executes Clear (ClearInput v y t x a b c r)
      (v::y::t::[]::[]::[]::[]::[]::[]::[]::[]::r) := by
  let bank0 := ClearInput v y t x a b c r
  let d := Flow.mass bank0
  have lenx : x.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lena : a.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenb : b.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenc : c.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ClearCode)
  have h0 := clearAt [v,y,t] (x) ([]::[]::[]::[]::a::b::c::r) (lenx)
  have h1 := clearAt [v,y,t,[],[],[],[],[]] (a) (b::c::r) (lena)
  have h2 := clearAt [v,y,t,[],[],[],[],[],[]] (b) (c::r) (lenb)
  have h3 := clearAt [v,y,t,[],[],[],[],[],[],[]] (c) (r) (lenc)
  exact h0.next (h1.next (h2.next (h3)))
#print axioms ClearOk
end SatReview.Gen.Hist.VM.Guarded
