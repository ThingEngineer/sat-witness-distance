import AxisFlow
namespace SatReview.Gen.Hist
open Names
def conversionsF (rank : Bus) : Nat → Flow
  | 0 => skipF
  | k+1 =>
    let w := rank.getD (k+1) R
    joinF (conversions rank k) (conversionsF rank k) fun _ =>
    joinF (convert w) (convertF w) fun _ => skipF

theorem conversionsSim {i : Nat} {rank : Bus} (pos : 0 < i)
    (a : InScope allNames i rank) (k : Nat) :
    Sim i (conversions rank k) (conversionsF rank k) := by
  have h := available pos false
  induction k with
  | zero => exact pureSim (x:=([] : Signals)) True.intro
  | succ k ih =>
    unfold conversions
    rw [steps,conversionsF]
    apply bindSim ih
    intro j ij acc ha
    apply bindSim (convertSim (h.up ij) (raiseScope (inside a (k+1) h.anchor) ij))
    intro t jt x hx
    exact pureSim ⟨hx,raiseScope ha jt⟩

def scoreF (rank : Bus) (r : Nat) (ps : Pairs) :=
  joinF (conversions rank (r-1)) (conversionsF rank (r-1))
    (fun xs => terminalsF xs.reverse ps)

theorem scoreSim {i r : Nat} {rank : Bus} {ps : Pairs}
    (pos : 0 < i) (a : InScope allNames i rank) (shape : AxisData r ps) :
    Sim i (scoring rank r ps) (scoreF rank r ps) := by
  have c := conversionsSim pos a (r-1)
  have t := terminalsSim (available (Nat.lt_of_lt_of_le pos c.run.grows) false)
    (reversed c.run.out) ps shape.tables (by rw [conversionLength];exact shape.space)
  exact composeSim (f:=fun xs => terminals xs.reverse ps) (q:=fun xs => terminalsF xs.reverse ps) c t

def scoreEnv (d : Input) (t : Nat) :=
  (scoreF (rankBus d.extra) d.r d.axes (cutoff d) (asBit t)).read

variable {d : Input}
theorem evalValid (axis : AxisData d.r d.axes) (t : Nat) :
    preserve (asBit t) (scoreEnv d t) (cutoff d) ∧ valid (scoreEnv d t) (back d).rows := by
  have u := rankScope d
  have q := scoreSim u.right u.left axis
  cases (scoreDet u.right u.left axis).existsFor (asBit t) with
  | intro a ha =>
    have e : preserve a (asBit t) (cutoff d) := fun j hj => (ha.left j hj).symm
    have h := q.agree a _ e ha.right
    exact ⟨keepBoth ha.left (keepTo h q.run.grows),stableRows q.run.rows h ha.right⟩

def forecast : Forecast := fun d z t => reducedLoss d z (scoreEnv d t)

theorem forecastCorrect (o : LayoutOK d) (z : Word (owners d).length) (t : Nat) :
    predicts d z t (forecast d z t) := by
  have u := evalValid o.axis t
  exact ⟨scoreEnv d t,keepTo u.left (Nat.le_trans o.fits (cutBound d)),u.right,rfl⟩

#print axioms conversionsSim
#print axioms scoreSim
#print axioms evalValid
#print axioms forecastCorrect
end SatReview.Gen.Hist
