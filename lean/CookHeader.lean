import EmitSATProgram
namespace SatReview.Gen.Hist.VM.Cook
open Names Iso Aff Selector
def attach : Listing := [.take 2 3 1 1,.put 0 true 2,.put 8 false 0]
def frameBank (x : Bits) (n : Nat) (y : Bits) (r : Bank) :=
  x::[]::tally n::[]::[]::[]::[]::[]::y::r

theorem addHeader (x : Bits) (k n : Nat) (r : Bank) :
    Runs attach (frameBank x n (tally k) r) (3*n+1)
      (frameBank (Forge.markers n x) 0 (tally (k+n)) r) := by
  induction n generalizing x k with
  | zero =>
    exact take2 (show At attach 0 (.take 2 3 1 1) from rfl)
      x [] [] ([]::[]::[]::[]::[]::tally k::r)
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (3*n),Nat.add_assoc,← Forge.markersSucc,
      Nat.add_succ k,← Nat.succ_add k]
    let u := tally n::[]::[]::[]::[]::[]::tally k::r
    have f := take2 (show At attach 0 (.take 2 3 1 1) from rfl)
      x [] (tally (n+1)) ([]::[]::[]::[]::[]::tally k::r)
    have g := Route.one (Step.put [] x ([]::u) (show At attach 1 (.put 0 true 2) from rfl))
    have h := Route.one (Step.put [true::x,[],tally n,[],[],[],[],[]] (tally k) r
      (show At attach 2 (.put 8 false 0) from rfl))
    exact ((f.join g).join h).join (ih (true::x) (k+1))

def unitClock : Clock := ⟨1,1⟩
theorem unitCount (n : Nat) : unitClock.bound n = n+1 := by
  unfold Clock.bound unitClock
  dsimp only
  rw [Nat.one_mul,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]

def prefixCode := connect (connect (connect (VM.counter unitClock) (Aff.discard 2))
  (Aff.push 0 false)) attach
def prefixFee := (((counterBudget unitClock).add (Budget.fixed 1)).add (Budget.fixed 1)).add (Forge.lin 3 1)
theorem prefixRun (x : Bits) (r : Bank) :
    Runs prefixCode (frameBank x 0 [] r) (prefixFee.clock.bound x.length)
      (frameBank (Tableau.stem x) 0 (tally x.length) r) := by
  let t := []::[]::[]::[]::[]::r
  have a := counterRun unitClock (placed _) x t
  rw [unitCount] at a
  have b : Runs (Aff.discard 2) (frameBank x (x.length+1) [] r) 1 (frameBank x x.length [] r) :=
    take2 (show At (Aff.discard 2) 0 (.take 2 1 1 1) from rfl) x [] (tally (x.length+1)) ([]::t)
  have c := pushRun [] x ([]::tally x.length::[]::t) false
  have d := addHeader (false::x) 0 x.length r
  rw [Nat.zero_add,← Start.countMarks] at d
  exact Runs.grow (((Runs.thenRun a b).thenRun c).thenRun d) (prefixFee.covers _)
#print axioms addHeader
#print axioms unitCount
#print axioms prefixRun
end SatReview.Gen.Hist.VM.Cook
