import UnaryCalcCost
namespace SatReview.Gen.Hist.VM.UnaryCalc
open Names Iso Aff Selector Schedule
structure Expr (f : Args → Nat) where
  listing : Listing
  time : Args → Nat
  cost : Fee time
  size : Fee f
  run : ∀ (y : Args) (z : Bits) s r, Runs listing (bank y z 0 s r) (time y) (bank y z (f y) s r)

variable {f g : Args → Nat}

def Expr.const (n : Nat) : Expr (fun _ => n) :=
  ⟨Schedule.literal n,_,Fee.fixed ((twiceTime n+1)*(digits n n).length),Fee.fixed n,
    fun y z s r => Schedule.literalRun (UnaryCalc.head y z) s (fields y r) n⟩

def Expr.left (a : Expr f) (b : Expr g) := connect (connect a.listing saveCount) b.listing

theorem Expr.leftRun (a : Expr f) (b : Expr g) (y : Args) (z : Bits) (s : Bits) (r : Bank) :
    Runs (a.left b) (bank y z 0 s r) (a.time y+Schedule.saveTime (f y)+b.time y)
      (bank y z (g y) (Schedule.counter (f y) s) r) :=
  ((a.run y z s r).thenRun (saveCountRun (UnaryCalc.head y z) _ s _)).thenRun (b.run y z _ r)

def Expr.add (a : Expr f) (b : Expr g) : Expr (fun y => f y+g y) :=
  ⟨connect (a.left b) (Schedule.cycle Schedule.inc),_,
    ((a.cost.add a.size.stashFee).add b.cost).add ((Fee.fixed 1).loop a.size),
    a.size.add b.size,fun y z s r => (a.leftRun b y z s r).thenRun (Schedule.addRun (UnaryCalc.head y z) s _ _ _)⟩

def Expr.mul (a : Expr f) (b : Expr g) : Expr (fun y => f y*g y) :=
  ⟨connect (a.left b) Schedule.product,_,
    ((a.cost.add a.size.stashFee).add b.cost).add (a.size.mulFee b.size),
    a.size.mul b.size,fun y z s r => (a.leftRun b y z s r).thenRun (Schedule.productRun (UnaryCalc.head y z) s _ _ _)⟩

def Expr.cast (a : Expr f) (e : ∀ y, f y = g y) : Expr g :=
  ⟨a.listing,a.time,a.cost,a.size.less (fun y => Nat.le_of_eq (e y).symm),fun y z s r => by
    rw [← e]; exact a.run y z s r⟩

def Expr.pow (a : Expr f) : (n : Nat) → Expr (fun y => f y^n)
  | 0 => (Expr.const 1).cast (fun _ => (Nat.pow_zero _).symm)
  | n+1 => ((Expr.pow a n).mul a).cast (fun _ => (Nat.pow_succ _ _).symm)


#print axioms Expr.leftRun
end SatReview.Gen.Hist.VM.UnaryCalc
