import ScheduleBatch
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Emit the same program without evaluating the proof-side polynomial
-- coefficients, which can be huge even when the listing is short.
def saveLeft (a b : Listing) := connect (connect a saveCount) b
def plusCode (a b : Listing) := connect (saveLeft a b) (cycle inc)
def timesCode (a b : Listing) := connect (saveLeft a b) product
def powerCode (a : Listing) : Nat → Listing
  | 0 => literal 1
  | i+1 => timesCode (powerCode a i) a
def expCode (a : Listing) := connect (connect a saveCount) exponential

theorem emitPower {f : Bits → Nat} (a : Calc f) (i : Nat) :
    (a.pow i).listing = powerCode a.listing i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : (a.pow (i+1)).listing = timesCode (a.pow i).listing a.listing := rfl
    rw [e,ih]
    rfl

def emitScale (p : Params) :=
  let s := read 0
  let w := read 1
  let d := powerCode s 8
  let c := literal p.copies
  let r := plusCode (timesCode (plusCode w w) c) (literal 1)
  let axis := plusCode (plusCode d (timesCode (plusCode (timesCode (literal 7) w)
    (timesCode (literal 2) d)) (expCode w))) (plusCode (literal 0) (timesCode (literal 28) d))
  let pair := plusCode axis (plusCode axis (timesCode (literal 6) (timesCode d d)))
  let n := timesCode (read 2) (literal p.rounds)
  plusCode s (plusCode r (plusCode (expCode r) (plusCode n
    (plusCode (timesCode pair c) (timesCode (timesCode d d) c)))))

variable {f g : Bits → Nat}
theorem plusEq (a : Calc f) (b : Calc g) :
    (a.add b).listing = plusCode a.listing b.listing := rfl
theorem timesEq (a : Calc f) (b : Calc g) :
    (a.mul b).listing = timesCode a.listing b.listing := rfl
theorem expEq (a : Calc f) (l : Cost (fun y => 2^f y)) :
    (a.exp l).listing = expCode a.listing := rfl
theorem constEq (n : Nat) : (Calc.const n).listing = literal n := rfl
theorem emitScaleEq (p : Params) : (getScale p).listing = emitScale p := by
  simp only [getScale,getPair,getAxis,getDim,getRounds,getAddr,plusEq,timesEq,expEq,
    constEq,emitPower]
  rfl

def emitSetup (p : Params) :=
  connect prepare (saveLeft (timesCode (read 2) (literal p.rounds))
    (timesCode (literal p.factor) (powerCode (emitScale p) p.degree)))

theorem emitSetupEq (p : Params) : setup p = emitSetup p := by
  unfold emitSetup
  rw [← emitScaleEq,← emitPower]
  rfl

def emitPlanner (p : Params) := connect (emitSetup p) (process record)
theorem emitPlannerEq (p : Params) : emitPlanner p = planner p := by
  rw [emitPlanner,← emitSetupEq]
  rfl

def emitBranch (C : Client) (p : Params) :=
  connect (connect (emitSetup p) (process C.body)) C.cleanup

theorem emitBranchEq (C : Client) (p : Params) : emitBranch C p = branch C p := by
  rw [emitBranch,← emitSetupEq]
  rfl
#print axioms emitPower
#print axioms plusEq
#print axioms timesEq
#print axioms expEq
#print axioms constEq
#print axioms emitScaleEq
#print axioms emitSetupEq
#print axioms emitPlannerEq
#print axioms emitBranchEq
end SatReview.Gen.Hist.VM.Schedule
