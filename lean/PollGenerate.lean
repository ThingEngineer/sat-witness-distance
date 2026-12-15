import PollTime
namespace SatReview.Gen.Hist.VM.Poll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {k n s u : Nat} {r : Bank} {w : Bits}
def fee (a b : Nat) := applyBudget (Forge.price (Poll.code a b)) spaceCost
def totalFee (a b : Nat) := applyBudget (fee a b).clock (capCost a b)
def generator (a b : Nat) : Piece := ⟨(Poll.code a b).code,(totalFee a b).clock⟩
def bank (p m : Bits) (n s : Nat) (r : Bank) :=
  Poll.head p m [] ++ ([]::Roster.ticks n::markers (s+1) []::r)
theorem generate (d : Input) (i a b : Nat) (r : Bank) (f : Framed k w) :
    Executes (generator a b) (Poll.input (Poll.pred d i) (margin d) w k r)
      (bank (Poll.pred d i) (margin d) (a*k) (b*hits d i k w) r) := by
  let p := Poll.pred d i
  let m := margin d
  let z := Flow.mass (Poll.input p m w k r)
  let u := cap a b z
  have h := fits d i a b r f
  have t := walk d i a b f h
  rw [Nat.zero_add,Nat.add_comm 1] at t
  have v := Forge.Walk.exit (Poll.head p m []) []
    (Roster.ticks (a*k)::markers (b*hits d i k w+1) []::r) t
    (Nat.le_trans h.left (Nat.le_add_left _ _))
  exact v.sound.grow (Nat.le_trans ((Poll.code a b).paid.covers (space u))
    (Nat.le_trans ((fee a b).covers u) ((totalFee a b).covers z)))
#print axioms generate
end SatReview.Gen.Hist.VM.Poll
