import DimensionsSlot0
namespace SatReview.Gen.Hist.VM.Dimensions
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} (P : Fitted.Plan α)
def layout {a b c d e f g : Bits → Nat} (u : Calc a) (v : Calc b) (w : Calc c)
    (x : Calc d) (y : Calc e) (z : Calc f) (q : Calc g) := (Flow.join Survey.measure
      (Flow.join (Flow.join (Quotas.compute q) Slot6)
      (Flow.join (Flow.join (Quotas.compute z) Slot5)
      (Flow.join (Flow.join (Quotas.compute y) Slot4)
      (Flow.join (Flow.join (Quotas.compute x) Slot3)
      (Flow.join (Flow.join (Quotas.compute w) Slot2)
      (Flow.join (Flow.join (Quotas.compute v) Slot1)
      (Flow.join (Quotas.compute u) Slot0))))))))
def machine := layout (getRank P) (getBits P) (getLevels P) (getGap P) (getPeriod P) (getRounds P) (getPadded P)
def startBank (y : Bits) (r : Bank) := Selector.start ⟨[],y,[],[]⟩ ([]::[]::[]::[]::[]::[]::[]::r)
def data (y : Bits) (r : Bank) :=
  Roster.ticks (rank P y)::
  Roster.ticks (bits P y)::
  Roster.ticks (levels P y)::
  Roster.ticks (D P y^(P.L-3))::
  Roster.ticks (2^rank P y)::
  Roster.ticks (rounds P y)::
  Roster.ticks (padded P y)::r
def finish (y : Bits) (r : Bank) := cell ⟨[],y,[],[]⟩ 0 [] (data P y r)

theorem produce (y : Bits) (r : Bank) :
    Executes (machine P) (startBank y r) (finish P y r) := by
  let h : Head := ⟨[],y,[],[]⟩

  have c1 : Executes (Flow.join (Quotas.compute (getBits P)) Slot1)
      (cell h 0 [] ([]::[]::Roster.ticks (levels P y)::Roster.ticks (D P y^(P.L-3))::Roster.ticks (2^rank P y)::Roster.ticks (rounds P y)::Roster.ticks (padded P y)::r))
      (cell h 0 [] ([]::Roster.ticks (bits P y)::Roster.ticks (levels P y)::Roster.ticks (D P y^(P.L-3))::Roster.ticks (2^rank P y)::Roster.ticks (rounds P y)::Roster.ticks (padded P y)::r)) :=
    Flow.link (Quotas.computeOk _ h _) (Slot1Ok _ _ _ _ _ _ _ _ _)
  have c2 : Executes (Flow.join (Quotas.compute (getLevels P)) Slot2)
      (cell h 0 [] ([]::[]::[]::Roster.ticks (D P y^(P.L-3))::Roster.ticks (2^rank P y)::Roster.ticks (rounds P y)::Roster.ticks (padded P y)::r))
      (cell h 0 [] ([]::[]::Roster.ticks (levels P y)::Roster.ticks (D P y^(P.L-3))::Roster.ticks (2^rank P y)::Roster.ticks (rounds P y)::Roster.ticks (padded P y)::r)) :=
    Flow.link (Quotas.computeOk _ h _) (Slot2Ok _ _ _ _ _ _ _ _ _)
  have c3 : Executes (Flow.join (Quotas.compute (getGap P)) Slot3)
      (cell h 0 [] ([]::[]::[]::[]::Roster.ticks (2^rank P y)::Roster.ticks (rounds P y)::Roster.ticks (padded P y)::r))
      (cell h 0 [] ([]::[]::[]::Roster.ticks (D P y^(P.L-3))::Roster.ticks (2^rank P y)::Roster.ticks (rounds P y)::Roster.ticks (padded P y)::r)) :=
    Flow.link (Quotas.computeOk _ h _) (Slot3Ok _ _ _ _ _ _ _ _ _)
  have c4 : Executes (Flow.join (Quotas.compute (getPeriod P)) Slot4)
      (cell h 0 [] ([]::[]::[]::[]::[]::Roster.ticks (rounds P y)::Roster.ticks (padded P y)::r))
      (cell h 0 [] ([]::[]::[]::[]::Roster.ticks (2^rank P y)::Roster.ticks (rounds P y)::Roster.ticks (padded P y)::r)) :=
    Flow.link (Quotas.computeOk _ h _) (Slot4Ok _ _ _ _ _ _ _ _ _)
  have c5 : Executes (Flow.join (Quotas.compute (getRounds P)) Slot5)
      (cell h 0 [] ([]::[]::[]::[]::[]::[]::Roster.ticks (padded P y)::r))
      (cell h 0 [] ([]::[]::[]::[]::[]::Roster.ticks (rounds P y)::Roster.ticks (padded P y)::r)) :=
    Flow.link (Quotas.computeOk _ h _) (Slot5Ok _ _ _ _ _ _ _ _ _)
  have c6 : Executes (Flow.join (Quotas.compute (getPadded P)) Slot6)
      (cell h 0 [] ([]::[]::[]::[]::[]::[]::[]::r))
      (cell h 0 [] ([]::[]::[]::[]::[]::[]::Roster.ticks (padded P y)::r)) :=
    Flow.link (Quotas.computeOk _ h _) (Slot6Ok _ _ _ _ _ _ _ _ _)
  exact (Flow.link (Survey.measureOk h _)
      (Flow.link c6
      (Flow.link c5
      (Flow.link c4
      (Flow.link c3
      (Flow.link c2
      (Flow.link c1
      (Flow.link (Quotas.computeOk (getRank P) h _) (Slot0Ok _ _ _ _ _ _ _ _ _)))))))))
#print axioms produce
end SatReview.Gen.Hist.VM.Dimensions
