import ResizeGuest
namespace SatReview.Gen.Hist.VM.Resize
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def bodyP (m : Program) (i : Nat) :=
  Flow.join (Flow.join parseP (copies i)) (Flow.join (stageP m) writeP)
def work (m : Program) (i : Nat) := Flow.join Intake.Enter (Flow.join (bodyP m i) DetGuest.leave)
def sizeFee (m : Program) (i : Nat) := applyBudget m.clock (Forge.lin (i+1) 0)
def fee (m : Program) (i : Nat) := Intake.clientFee (sizeFee m i).clock 18 (work m i)
def program (m : Program) (i : Nat) := OutputLaw.driver (sizeFee m i).clock
  (Resize.fee m i).clock (work m i).code 18

theorem bound (i j : Nat) (s : Bits) :
    (repeatHeader j s i).length ≤ (i+1)*(unary j s).length := by
  induction i with
  | zero =>
    rw [Nat.one_mul,unarySize]
    exact Nat.le_add_left _ _
  | succ i ih =>
    rw [repeatHeader,unarySize,Nat.succ_mul,Nat.add_comm _ (unary j s).length]
    exact Nat.add_le_add (by rw [unarySize]; exact Nat.le_add_right _ _) ih

theorem enough (m : Program) (i j : Nat) (s : Bits) :
    fuel m (repeatHeader j s i) ≤ (sizeFee m i).clock.bound (unary j s).length :=
  Nat.le_trans (monotoneClock _ (Resize.bound i j s)) ((sizeFee m i).covers _)

theorem client (m : Program) (i j : Nat) (s : Bits) :
    OutputLaw.Client (sizeFee m i).clock (Resize.fee m i).clock (work m i).code 18
      (unary j s) (Measure.reply m (repeatHeader j s i) (Resize.fit j)) := by
  apply Intake.pay _ _ (work m i)
  intro b l
  let x := repeatHeader j s i
  let y := (run m x (b.take (fuel m x))).snd
  have p := Flow.link (headerOk j s (Resize.spare b)) (copiesOk i j s (Resize.spare b))
  have t := stageOk m x b j (Nat.le_trans (Resize.enough m i j s) (Nat.le_of_eq l.symm))
  have a := Flow.link p (Flow.link t (writeOk j y (VM.zeros 10)))
  have e := DetGuest.leaveOk (Resize.fit j y) (y.drop j::VM.zeros 16)
  exact ⟨_,Active.chain (Intake.EnterOk (unary j s) b []) (Active.chain (p:=bodyP m i) a e)⟩

theorem law (m : Program) (i j : Nat) (s : Bits) :
    Measure.Match (Measure.change (Resize.fit j) (Measure.machine m (repeatHeader j s i)))
      (Measure.machine (Resize.program m i) (unary j s)) :=
  Measure.adapt (Resize.enough m i j s) (Resize.client m i j s)
#print axioms bound
#print axioms enough
#print axioms client
#print axioms law
end SatReview.Gen.Hist.VM.Resize
