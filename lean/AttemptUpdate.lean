import AttemptRestore
namespace SatReview.Gen.Hist.VM.Attempt
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def merge := Forge.fork 3 (fun v => Forge.fork 10 (fun a => Forge.put 10 (a || v)))
def merged : Piece := ⟨merge.code,Forge.price merge⟩
theorem mergeOk (x z : Bits) (u : Nat) (v a : Bool) (r : Bank) :
    Executes merged (outlet x z u v ([a]::r))
      ([]::[]::[]::[]::[]::[]::[]::z::tally u::x::[a || v]::r) := by
  apply Flow.charge (p:=merge)
  apply chooseBit [[],[],[]] [] ([]::[]::[]::z::tally u::x::[a]::r) v
    (fun w => Forge.fork 10 (fun c => Forge.put 10 (c || w)))
  apply chooseBit [[],[],[],[],[],[],[],z,tally u,x] [] r a (fun c => Forge.put 10 (c || v))
  exact write _ [[],[],[],[],[],[],[],z,tally u,x] [] r _

def update (m : Program) := Flow.join (single m) (Flow.join merged Restore)
theorem updateOk (m : Program) (x b : Bits) (u : Nat) (a : Bool) (r : Bank)
    (h : fuel m x ≤ u) (l : u ≤ b.length) :
    Executes (update m) (inlet x b u ([a]::r))
      (inlet x (b.drop u) u ([a || BoostSAT.attempt m x (b.take u)]::r)) :=
  Flow.link (singleOk m x b u ([a]::r) h l)
    (Flow.link (mergeOk x (b.drop u) u _ a r) (RestoreOk _ _ x _))
#print axioms mergeOk
#print axioms updateOk
end SatReview.Gen.Hist.VM.Attempt
