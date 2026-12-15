import SurveyVotesClean
namespace SatReview.Gen.Hist.VM.SurveyVotes
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def collect := Forge.fork 0 (fun b => put 20 b)
def store : Piece := ⟨collect.code,Forge.price collect⟩
def sub : Piece := ⟨Character.down.code,Forge.price Character.down⟩
def done (b : Bool) (p m w n t l y g o z : Bits) (r : Bank) :=
  [b]::[]::[]::[]::p::m::[]::[]::[]::[]::w::n::t::l::[]::[]::[]::y::g::o::z::r
theorem collectOk (b : Bool) (p m w n t l y g o z : Bits) (r : Bank) :
    Executes SurveyVotes.store (done b p m w n t l y g o z r)
      (CleanInput p m w n t l y g o (b::z) r) := by
  apply Flow.charge (p:=collect)
  exact chooseBit [] [] ([]::[]::[]::p::m::[]::[]::[]::[]::w::n::t::l::[]::[]::[]::y::g::o::z::r)
    b (fun v => put 20 v) (Forge.write _ [[],[],[],[],p,m,[],[],[],[],w,n,t,l,[],[],[],y,g,o] z r b)
def finish := Flow.join SurveyVotes.store (Flow.join Clean sub)
theorem finishOk (b : Bool) (p m w n t l y g o z : Bits) (r : Bank) :
    Executes SurveyVotes.finish (done b p m w n t l y g o z r)
      (LoadInput (Character.dec y) m w n g o (b::z) r) :=
  Flow.link (collectOk b p m w n t l y g o z r)
    (Flow.link (CleanOk p m w n t l y g o (b::z) r)
      (Flow.charge (Character.downOk y _ (Flow.field (x:=LoadInput y m w n g o (b::z) r) (.head _)))))
#print axioms collectOk
#print axioms finishOk
end SatReview.Gen.Hist.VM.SurveyVotes
