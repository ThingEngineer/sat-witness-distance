import PollPush
namespace SatReview.Gen.Hist.VM.Poll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def load : Piece := ⟨Load.code,Forge.price Load⟩
def raise (a b : Nat) : Piece := ⟨(award a b).code,Forge.price (award a b)⟩
def step (a b : Nat) := Flow.join Poll.load (Flow.join Ballot.machine (Poll.raise a b))
def unit (a b : Nat) : Forge.Block := ⟨(step a b).code,_,accounts (step a b).clock⟩
def code (a b : Nat) := each 7 (Poll.unit a b)
theorem loadOk (p m x w : Bits) (k n s : Nat) (r : Bank) :
    Executes Poll.load (desk p m (packetWord x w) k n s r)
      (p::x::m::[]::p::m::w::bottom k n s r) := by
  let z := desk p m (packetWord x w) k n s r
  exact Flow.charge (LoadOk p m x w _ (Flow.field (x:=z) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (Flow.field (x:=z) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (Matrix.divide x w (Flow.field (x:=z) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))).left)
def pred (d : Input) (i : Nat) := Ballot.predictions d i
def margin (d : Input) := Roster.ticks (Ballot.margin d)
theorem stepOk (d : Input) (i a b : Nat) (x w : Bits) (k n s : Nat) (r : Bank) :
    Executes (step a b) (desk (Poll.pred d i) (margin d) (packetWord x w) k n s r)
      (desk (Poll.pred d i) (margin d) w k (n+a) (s+b*bit (fromSaved d i x)) r) :=
  Flow.link (loadOk _ _ _ _ _ _ _ _)
    (Flow.link (Ballot.evaluate d i x (Poll.pred d i::margin d::w::bottom k n s r))
      (Flow.charge (awardOk _ a b _ _ _ _ _ _ _ _)))
#print axioms loadOk
#print axioms stepOk
end SatReview.Gen.Hist.VM.Poll
