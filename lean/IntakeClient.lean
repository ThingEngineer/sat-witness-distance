import IntakeExit
namespace SatReview.Gen.Hist.VM.Intake
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def work (m : Program) (d : Nat) :=
  Flow.join Enter (Flow.join (initP m d) (Flow.join (Restrict.searchP m) Exit))

def inputSize (c : Clock) (k : Nat) :=
  (Forge.lin 2 1).add ((Budget.fixed 1).add
    ((((Budget.fixed 2).mul (clockBudget c)).add (Budget.fixed 1)).add
      (Budget.fixed (VM.pack ([]::VM.zeros k)).length)))
def clientFee (c : Clock) (k : Nat) (p : Piece) := applyBudget p.clock (inputSize c k)

theorem pay (c : Clock) (k : Nat) (p : Piece) (x : Bits) (f : OutputLaw.Response)
    (h : ∀ b : Bits, b.length = c.bound x.length →
      ∃ r, Active.RunsOn p (OutputLaw.Input x b k) (f b::r)) :
    OutputLaw.Client c (clientFee c k p).clock p.code k x f := by
  intro b l
  cases h b l with
  | intro r a =>
    refine ⟨r,?_⟩
    unfold Active.RunsOn OutputLaw.Input at a
    rw [VM.pack,frameLength,VM.pack,frameLength,VM.pack,frameLength,l] at a
    exact Runs.grow a ((clientFee c k p).covers x.length)

theorem uniform : Reverse.Uniform := by
  intro m d
  refine ⟨(work m d).code,18,(clientFee (BoostSAT.fee m d).clock 18 (work m d)).clock,?_⟩
  intro n g _
  apply pay _ _ (work m d)
  intro b l
  let x := putCNF g []
  let L := x.length
  let s := BoostSAT.recover m d g b
  have a := EnterOk x b []
  have f := initOk m d g b []
  have h := Restrict.recovery m d g b [[]] l
  have z := ExitOk (b.drop (n*BoostSAT.stage m d L)) (tally (BoostSAT.width m L))
    (unary n []) s.answer [s.rest,Roster.ticks (BoostSAT.calls d L),[]]
  exact ⟨_,Active.chain a (Active.chain (p:=initP m d) f
    (Active.chain (p:=Restrict.searchP m) h z))⟩
#print axioms pay
#print axioms uniform
end SatReview.Gen.Hist.VM.Intake
