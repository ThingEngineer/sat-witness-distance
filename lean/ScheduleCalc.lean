import ScheduleCost
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def inputs (y : Bits) (r : Bank) :=
  tally (span y)::tally (width y)::tally (counts y).fst::r

def cell (h : Head) (a : Nat) (s : Bits) (r : Bank) := mem h a 0 s (inputs h.y r)

-- A compiled arithmetic expression always returns in register 4.
-- Registers 5 and 6 are scratch, and 7 is the nested operand stack.
structure Calc (f : Bits → Nat) where
  listing : Listing
  time : Bits → Nat
  cost : Cost time
  size : Cost f
  run : ∀ (h : Head) s r, Runs listing (cell h 0 s r) (time h.y) (cell h (f h.y) s r)

variable {f g : Bits → Nat}

def Calc.const (n : Nat) : Calc (fun _ => n) :=
  ⟨literal n,_,Cost.fixed ((twiceTime n+1)*(digits n n).length),Cost.fixed n,
    fun h s r => literalRun h s (inputs h.y r) n⟩

def Calc.left (a : Calc f) (b : Calc g) := connect (connect a.listing saveCount) b.listing

theorem Calc.leftRun (a : Calc f) (b : Calc g) (h : Head) (s : Bits) (r : Bank) :
    Runs (a.left b) (cell h 0 s r) (a.time h.y+saveTime (f h.y)+b.time h.y)
      (cell h (g h.y) (counter (f h.y) s) r) :=
  ((a.run h s r).thenRun (saveCountRun h _ s _)).thenRun (b.run h _ r)

def Calc.add (a : Calc f) (b : Calc g) : Calc (fun y => f y+g y) :=
  ⟨connect (a.left b) (cycle inc),_,
    ((a.cost.add a.size.stashFee).add b.cost).add ((Cost.fixed 1).loop a.size),
    a.size.add b.size,fun h s r => (a.leftRun b h s r).thenRun (addRun h s _ _ _)⟩

def Calc.mul (a : Calc f) (b : Calc g) : Calc (fun y => f y*g y) :=
  ⟨connect (a.left b) product,_,
    ((a.cost.add a.size.stashFee).add b.cost).add (a.size.mulFee b.size),
    a.size.mul b.size,fun h s r => (a.leftRun b h s r).thenRun (productRun h s _ _ _)⟩

def Calc.exp (a : Calc f) (l : Cost (fun y => 2^f y)) : Calc (fun y => 2^f y) :=
  ⟨connect (connect a.listing saveCount) exponential,_,
    (a.cost.add a.size.stashFee).add (a.size.expFee l),l,fun h s r =>
    ((a.run h s r).thenRun (saveCountRun h _ s _)).thenRun (expRun h s _ _)⟩

def Calc.cast (a : Calc f) (e : ∀ y, f y = g y) : Calc g :=
  ⟨a.listing,a.time,a.cost,a.size.less (fun y => Nat.le_of_eq (e y).symm),fun h s r => by
    rw [← e]; exact a.run h s r⟩

def Calc.pow (a : Calc f) : (n : Nat) → Calc (fun y => f y^n)
  | 0 => (Calc.const 1).cast (fun _ => (Nat.pow_zero _).symm)
  | n+1 => ((Calc.pow a n).mul a).cast (fun _ => (Nat.pow_succ _ _).symm)

#print axioms Calc.leftRun
end SatReview.Gen.Hist.VM.Schedule
