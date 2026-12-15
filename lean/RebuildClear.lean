import RebuildRank
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ClearCode := wipe 2 ;; wipe 16 ;; wipe 17 ;; wipe 18 ;; wipe 19
def Clear : Flow.Piece := ⟨ClearCode.code,Forge.price ClearCode⟩
def ClearInput (g i c z o x t b w m j : Bits) (r : Bank) :=
  g::i::c::[]::z::o::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::c::t::b::w::[]::[]::[]::[]::[]::m::[]::j::r
theorem ClearOk (g i c z o x t b w m j : Bits) (r : Bank) :
    Executes Clear (ClearInput g i c z o x t b w m j r)
      (g::i::[]::[]::z::o::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::m::[]::j::r) := by
  let bank0 := ClearInput g i c z o x t b w m j r
  let d := Flow.mass bank0
  have lenc : c.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lent : t.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenb : b.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenw : w.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=ClearCode)
  have h0 := clearAt [g,i] (c) ([]::z::o::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::c::t::b::w::[]::[]::[]::[]::[]::m::[]::j::r) (lenc)
  have h1 := clearAt [g,i,[],[],z,o,[],[],[],[],[],x,[],[],[],[]] (c) (t::b::w::[]::[]::[]::[]::[]::m::[]::j::r) (lenc)
  have h2 := clearAt [g,i,[],[],z,o,[],[],[],[],[],x,[],[],[],[],[]] (t) (b::w::[]::[]::[]::[]::[]::m::[]::j::r) (lent)
  have h3 := clearAt [g,i,[],[],z,o,[],[],[],[],[],x,[],[],[],[],[],[]] (b) (w::[]::[]::[]::[]::[]::m::[]::j::r) (lenb)
  have h4 := clearAt [g,i,[],[],z,o,[],[],[],[],[],x,[],[],[],[],[],[],[]] (w) ([]::[]::[]::[]::[]::m::[]::j::r) (lenw)
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms ClearOk
end SatReview.Gen.Hist.VM.Rebuild
