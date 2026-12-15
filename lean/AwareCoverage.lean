import AwareBoth
namespace SatReview.Gen.Hist.VM.Aware
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Knowledge
variable {c i : Nat} {a : Env} {es : Knowledge.Table}
theorem coverage (d : Input) (o : LayoutOK d) (t : Nat) (b : Gen.Block) (n : Nat)
    (e : d.axes = TwinAxis.axes b n) (h : b.rows.length = 2^b.width)
    (l : d.r = (TwinAxis.width b n + TwinAxis.width b n)+1) :
    Ledger.Valid (Circuit.evaluated d t).fst (scoreEnv d t) (cutoff d) (record d).next := by
  cases addressReady d o t with
  | intro es u =>
    have len : (addressBus d).length = TwinAxis.width b n + TwinAxis.width b n := by rw [busSize,l]; rfl
    have eq : Signal.rest d = (terminalsLog (addressBus d) (TwinAxis.axes b n) (converted d).next).gates := by
      rw [Signal.rest,e]
    have v := u.right.right.right.right
    rw [eq] at v
    have g := u.right.right.right.left
    have p : cutoff d ≤ (converted d).next := by
      rw [converted,Signal.cursor]
      exact Nat.le_add_right _ _
    have y := both b h n _ len u.right.right.left u.right.left.root p v
    have j : (record d).next = (terminals (addressBus d) (TwinAxis.axes b n) (converted d).next).next := by
      rw [← e]; rfl
    rw [u.left,eq,j]
    exact finish (Knowledge.start _ _) (g.join y)
theorem scoreValid {α : Exponent} {n : Nat} (P : Fitted.Plan α) (g : CNF n) (v : HistoryState) (i : Nat) :
    let d := Fitted.stage P g v
    Ledger.Valid (Circuit.evaluated d i).fst (scoreEnv d i) (cutoff d) (record d).next :=
  Aware.coverage (Fitted.stage P g v) (stageLayout (Fitted.layout P g) v) i P.b (Fitted.height P g) rfl
    P.sized.rows (Fitted.rankSize P g v)
#print axioms coverage
#print axioms scoreValid
end SatReview.Gen.Hist.VM.Aware
