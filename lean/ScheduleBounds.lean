import ScheduleCalc
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def spanCost : Cost span := ⟨⟨2,1⟩,sizeBound⟩
def dimCost : Cost dim := spanCost.pow 8

def rowFee : Cost (fun y => 2^width y) :=
  ((Cost.fixed 4).mul ((dimCost.add (Cost.fixed 1)).pow 3)).less (by
    intro y
    have t := Nat.le_of_lt (Walsh.widthCost (dim y))
    have e (n : Nat) : Walsh.triples n = n^3 := by
      rw [Walsh.triples,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,
        Rank.reassoc]
    rw [e] at t
    exact t)

def widthFee : Cost width := rowFee.less (fun _ => Nat.le_of_lt (Walsh.expLarge _))

def periodFee (p : Params) : Cost (fun y => 2^addr p y) :=
  (((rowFee.mul rowFee).pow p.copies).mul (Cost.fixed 2)).less (by
    intro y
    rw [addr,Nat.pow_succ,← powerRepeat,powJoin]
    exact Nat.le_refl _)

def nFee : Cost (fun y => (counts y).fst) :=
  Cost.size.less (fun y => Nat.le_trans (Nat.le_add_right _ _) (itemsBound Phase.head y))

def getSpan : Calc span :=
  ⟨read 0,_,spanCost.readFee,spanCost,fun h s r =>
    readRun h s [] (tally (width h.y)::tally (counts h.y).fst::r) (span h.y)⟩

def getWidth : Calc width :=
  ⟨read 1,_,widthFee.readFee,widthFee,fun h s r =>
    readRun h s [tally (span h.y)] (tally (counts h.y).fst::r) (width h.y)⟩

def getN : Calc (fun y => (counts y).fst) :=
  ⟨read 2,_,nFee.readFee,nFee,fun h s r =>
    readRun h s [tally (span h.y),tally (width h.y)] r (counts h.y).fst⟩

theorem periodPaid (p : Params) (y : Bits) :
    2^addr p y ≤ (periodFee p).clock.bound y.length := (periodFee p).pays y
#print axioms periodPaid
end SatReview.Gen.Hist.VM.Schedule
