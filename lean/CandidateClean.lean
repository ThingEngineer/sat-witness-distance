import CandidateVerifier
namespace SatReview.Gen.Hist.VM.Candidate
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def CleanCode := wipe 0 ;; wipe 1 ;; wipe 2 ;; wipe 3 ;; wipe 4
def Clean : Flow.Piece := ⟨CleanCode.code,Forge.price CleanCode⟩
def CleanInput (a b c z e v : Bits) (r : Bank) :=
  a::b::c::z::e::v::r
theorem CleanOk (a b c z e v : Bits) (r : Bank) :
    Executes Clean (CleanInput a b c z e v r)
      ([]::[]::[]::[]::[]::v::r) := by
  let bank0 := CleanInput a b c z e v r
  let d := Flow.mass bank0
  have lena : a.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenb : b.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lenc : c.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lend : z.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have lene : e.length ≤ d := by
    apply Flow.field (x:=bank0)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  apply Flow.charge (p:=CleanCode)
  have h0 := clearAt [] (a) (b::c::z::e::v::r) (lena)
  have h1 := clearAt [[]] (b) (c::z::e::v::r) (lenb)
  have h2 := clearAt [[],[]] (c) (z::e::v::r) (lenc)
  have h3 := clearAt [[],[],[]] (z) (e::v::r) (lend)
  have h4 := clearAt [[],[],[],[]] (e) (v::r) (lene)
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms CleanOk
end SatReview.Gen.Hist.VM.Candidate
