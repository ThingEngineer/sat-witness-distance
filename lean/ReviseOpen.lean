import ReviseUpdate
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def entry (s : SurveyVotes.Tape) (v : HistoryState) (r : Bank) :=
  Sift.entry s (historyBits v) ([]::Roster.ticks s.width::r)
def unpack : Piece := ⟨(fetch 23 24).code,Forge.price (fetch 23 24)⟩
theorem readHistory (s : SurveyVotes.Tape) (v : HistoryState) (r : Bank) :
    Executes Revise.unpack (entry s v r) (Sift.entry s (Revise.maps v) (meta v s.width r)) := by
  let x := entry s v r
  let y := ones s.width
  let m := s.margin
  let w := s.records
  let n := s.count
  let g := s.gates
  let o := s.owners
  let k := Roster.ticks (2^s.width)
  let b := Roster.ticks s.width
  have l := Matrix.divide (Forge.binary v.snd) (Revise.maps v) (d:=Flow.mass x)
    (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))
  exact Flow.charge (fetchAt (i:=23) (j:=24) (F:=fun U V => y::[]::[]::[]::[]::m::[]::[]::[]::[]::w::n::[]::[]::[]::[]::[]::[]::g::o::[]::k::[]::U::V::b::r)
    ⟨fun V => ⟨[y,[],[],[],[],m,[],[],[],[],w,n,[],[],[],[],[],[],g,o,[],k,[]],V::b::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[y,[],[],[],[],m,[],[],[],[],w,n,[],[],[],[],[],[],g,o,[],k,[],U],b::r,rfl,fun _ => rfl⟩⟩
    (Forge.binary v.snd) (Revise.maps v) l.left)
#print axioms readHistory
end SatReview.Gen.Hist.VM.Revise
