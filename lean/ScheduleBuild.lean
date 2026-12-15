import ScheduleBounds
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
def getDim : Calc dim := getSpan.pow 8

def getAddr (p : Params) : Calc (addr p) :=
  (((getWidth.add getWidth).mul (Calc.const p.copies)).add (Calc.const 1))

def getRounds (p : Params) : Calc (rounds p) :=
  getN.mul (Calc.const p.rounds)

def getAxis : Calc (fun y => axisCost (dim y) (width y)) :=
  let r := ((Calc.const 7).mul getWidth).add ((Calc.const 2).mul getDim)
  (getDim.add (r.mul (getWidth.exp rowFee))).add
    ((Calc.const 0).add ((Calc.const 28).mul getDim))

def getPair : Calc (fun y => pairCost (dim y) (width y)) :=
  getAxis.add (getAxis.add ((Calc.const 6).mul (getDim.mul getDim)))

def getScale (p : Params) : Calc (scale p) :=
  let pairs := getPair.mul (Calc.const p.copies)
  let outputs := (getDim.mul getDim).mul (Calc.const p.copies)
  let r := getAddr p
  getSpan.add (r.add ((r.exp (periodFee p)).add ((getRounds p).add (pairs.add outputs))))

def getAllot (p : Params) : Calc (allot p) :=
  (Calc.const p.factor).mul ((getScale p).pow p.degree)

def build (p : Params) := (getRounds p).left (getAllot p)

def buildFee (p : Params) :=
  let a := getRounds p
  (a.cost.add a.size.stashFee).add (getAllot p).cost

def armed (p : Params) (h : Head) (r : Bank) :=
  cell h (allot p h.y) (counter (rounds p h.y) []) r

theorem buildRun (p : Params) (h : Head) (r : Bank) :
    Runs (build p) (cell h 0 [] r) ((buildFee p).clock.bound h.y.length) (armed p h r) :=
  ((getRounds p).leftRun (getAllot p) h [] r).grow ((buildFee p).pays h.y)
#print axioms buildRun
end SatReview.Gen.Hist.VM.Schedule
