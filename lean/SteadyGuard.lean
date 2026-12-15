import SteadyCopy
namespace SatReview.Gen.Hist.VM.Steady
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def clean : Piece := ⟨(wipe 3).code,Forge.price (wipe 3)⟩
def guard := Flow.join Copy (Flow.join Guarded.read (Flow.join Guarded.probe clean))
def mark (b : Bool) (y t : Bits) (r : Bank) := [b]::y::t::[]::[]::[]::[]::[]::r
theorem cleanOk (b : Bool) (y t x : Bits) (r : Bank) :
    Executes clean ([b]::y::t::x::[]::[]::[]::[]::r) (mark b y t r) :=
  Flow.charge (p:=wipe 3) (clearAt [[b],y,t] x ([]::[]::[]::[]::r)
    (Flow.field (x:=[b]::y::t::x::[]::[]::[]::[]::r) (.tail _ (.tail _ (.tail _ (.head _))))))
theorem check (y : Bits) (v : HistoryState) (j : Nat) (r : Bank) :
    Executes (Flow.join Guarded.read (Flow.join Guarded.probe clean))
      (Guarded.start y (historyBits v) (Roster.ticks j) r)
      (mark (Guarded.test j v.snd) y (historyBits v) r) :=
  Flow.link (Guarded.readOk y (Forge.binary v.snd) (Revise.maps v) (Roster.ticks j) r)
    (Flow.link (Guarded.probeOk y (historyBits v) (Forge.binary v.snd) (j+1) r) (cleanOk _ _ _ _ r))
variable {α : Exponent} {n : Nat} (P : Fitted.Plan α) (m : Program) (g : CNF n) (v : HistoryState) (r : Bank)

def flag := Guarded.test (Fitted.base P g).r v.snd
def suffix := putCNF g []::historyBits v::rest P g r
theorem guardOk : Executes guard (bank P g v r) ([flag P g v]::suffix P g v r) := by
  let t := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::extra P g r
  have a : Executes Copy (bank P g v r)
      (Guarded.start (putCNF g []) (historyBits v) (Roster.ticks (Fitted.base P g).r) t) :=
    CopyOk _ _ _ _ _ _ _ _ _ _ _ _ r
  exact Flow.link a (check _ v _ t)
#print axioms cleanOk
#print axioms check
#print axioms guardOk
end SatReview.Gen.Hist.VM.Steady
