import ScheduleShape
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Keep the constants separate so the same machine can be tested at
-- small values. The instantiation below uses the full project parameters.
structure Params where
  copies : Nat
  rounds : Nat
  factor : Nat
  degree : Nat

def params (q : Chance) (m : Program) : Params :=
  ⟨square (Walsh.sideLength q),roundsFactor q+roundsFactor q,stageFactor q m,stagePower m⟩

def span (y : Bits) := (counts y).fst+2+(counts y).snd
def dim (y : Bits) := span y ^ 8
def width (y : Bits) := Walsh.addressWidth (dim y)
def addr (p : Params) (y : Bits) := (width y + width y)*p.copies+1
def rounds (p : Params) (y : Bits) := (counts y).fst*p.rounds
def scale (p : Params) (y : Bits) :=
  span y + (addr p y + (2^addr p y + (rounds p y +
    (pairCost (dim y) (width y)*p.copies + dim y*dim y*p.copies))))
def allot (p : Params) (y : Bits) := p.factor*(scale p y)^p.degree
def total (p : Params) (y : Bits) := rounds p y * allot p y

variable {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)

theorem roundsExact : rounds (params q m) (putCNF g []) = stageCap q (instanceAt q g) := by
  rw [rounds,countExact]
  rfl

theorem scaleExact : scale (params q m) (putCNF g []) = votingScale q (instanceAt q g) := by
  let d := Walsh.dimension (n+1) g.length
  let L := Walsh.sideLength q
  let y := putCNF g []
  have a : span (putCNF g []) = n+1+2+g.length := by unfold span; rw [countExact]
  have v : dim y = d := congrArg (fun s => s^8) a
  have u : (instanceAt q g).r = addr (params q m) y := by
    rw [addr,width,v]
    exact Walsh.packedBits g d L
  have t : (instanceAt q g).source.length = g.length := sourceSize g
  have w : (instanceAt q g).w = n+1+2 := rfl
  have z : pairBudget (instanceAt q g).axes = pairCost d (Walsh.addressWidth d)*square L :=
    tablesExact d _
  have e : outputCount (instanceAt q g).axes = d*d*square L := (Walsh.copiesSize d _).right
  rw [votingScale,w,t,u,z,e,scale,roundsExact,width,v,a,Nat.add_assoc,Nat.add_left_comm g.length]
  rfl

theorem allotExact : allot (params q m) (putCNF g []) =
    stageAllowance q m (votingScale q (instanceAt q g)) := by
  rw [allot,scaleExact]
  rfl

theorem totalExact : total (params q m) (putCNF g []) = coinBudget q m (instanceAt q g) := by
  rw [total,roundsExact,allotExact]
  rfl
#print axioms roundsExact
#print axioms scaleExact
#print axioms allotExact
#print axioms totalExact
end SatReview.Gen.Hist.VM.Schedule
