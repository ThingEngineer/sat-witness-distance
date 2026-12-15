import SpliceMeaning
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
structure Piece where
  code : Listing
  clock : Clock

def mass (a : Bank) := (VM.pack (arena a)).length
def accounts (c : Clock) : Budget c.bound := ⟨c,fun _ => Nat.le_refl _⟩
def growthFee (c : Clock) := together (lin 2 2) ((Budget.fixed 4).mul (accounts c))
def joinFee (c b : Clock) := together (accounts c) (applyBudget b (growthFee c))
def join (p q : Piece) : Piece := ⟨connect p.code q.code,(joinFee p.clock q.clock).clock⟩
def Executes (p : Piece) (x y : Bank) :=
  Runs p.code (arena x) (p.clock.bound (mass x)) (arena y)

variable {p q : Piece} {x y z : Bank}
theorem room (h : Executes p x y) :
    mass y ≤ 2*mass x+2+4*p.clock.bound (mass x) := by
  have u : distance (arena y) ≤ distance (arena x)+4*p.clock.bound (mass x) := routeSize h
  rw [distanceEq (arena x)] at u
  exact Nat.le_trans (packBound _) u

theorem link (h : Executes p x y) (k : Executes q y z) : Executes (join p q) x z := by
  have b := Runs.grow k (monotoneClock q.clock (room h))
  exact (Runs.thenRun h b).grow ((joinFee p.clock q.clock).covers (mass x))

def program (p : Piece) := timedDevice p.code p.clock
theorem execute (h : Executes p x y) (coins : Bits) :
    run (program p) (VM.pack (arena x)) coins = (true,VM.pack (arena y)) :=
  timedDeviceRun h p.clock (Nat.le_refl _) coins
#print axioms room
#print axioms link
#print axioms execute
end SatReview.Gen.Hist.VM.Flow
