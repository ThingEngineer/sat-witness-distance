import QueryCharges
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def powerSize : Nat → Expr
  | 0 => .value 1
  | n+1 => .times (powerSize n) .size

structure Params where
  rounds : Nat
  weight : Nat
  clock : Clock

def config (q : Chance) (m : Program) : Params :=
  ⟨roundsFactor q+roundsFactor q,square (markScale q),m.clock⟩
def fuelExpr (p : Params) := Expr.times (.value p.clock.factor) (powerSize p.clock.power)
def countExpr (p : Params) :=
  Expr.times (.times (.value 16) (.times .vars (.value p.rounds))) (.value p.weight)
def needExpr (p : Params) := Expr.times (countExpr p) (fuelExpr p)

theorem powerEval (s n k : Nat) : evalAt s n (powerSize k) = (s+1)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powerSize,evalAt,ih,Nat.pow_succ]; rfl

theorem fuelEval (p : Params) (s n : Nat) : evalAt s n (fuelExpr p) = p.clock.bound s := by
  rw [fuelExpr,evalAt,powerEval]
  rfl

variable (q : Chance) (m : Program) (base : Input) (x : HistoryState)

theorem sampleEval (s : Nat) :
    evalAt s base.n (countExpr (config q m)) = sampleSize q (stageCap q base) := rfl

theorem needed :
    let d := atStage base x
    evalAt (restrictedPacket d).length base.n (needExpr (config q m)) =
      stageBits q (stageCap q base) m d := by
  dsimp only
  rw [needExpr,evalAt,fuelEval,sampleEval]
  rfl
#print axioms powerEval
#print axioms fuelEval
#print axioms sampleEval
#print axioms needed
end SatReview.Gen.Hist.VM.Query
