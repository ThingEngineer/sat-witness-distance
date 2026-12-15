import SurveyVotesSpace
namespace SatReview.Gen.Hist.VM.SurveyVotes
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def vector (f : Nat → Bool) : Nat → Bits → Bits
  | 0,z => z
  | k+1,z => vector f k (f k::z)
theorem shift (f : Nat → Bool) (i : Nat) (y : Bits) :
    vector f (i+1) y = f 0::vector (fun j => f (j+1)) i y := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih => exact ih (f (i+1)::y)
theorem vectorEq (f : Nat → Bool) (k : Nat) (z : Bits) :
    vector f k z = serialize k f ++ z := by
  induction k generalizing f z with
  | zero => rfl
  | succ k ih =>
    rw [shift,serialize,List.cons_append]
    apply congrArg (List.cons _)
    exact ih _ _
def unit (a b : Nat) : Forge.Block := ⟨(step a b).code,_,accounts (step a b).clock⟩
def code (a b : Nat) := each 21 (SurveyVotes.unit a b)
variable {s : Tape} {u k a b : Nat} {f : Nat → Bool} {r : Bank} {z : Bits}
theorem walk (p : Correct s a b f) (h : Cover s u r) (l : z.length+k ≤ u) (e : k ≤ 2^s.width) :
    Forge.Walk (space u) 21 (SurveyVotes.unit a b) k (desk s k z r)
      (desk s 0 (vector f k z) r) := by
  induction k generalizing z with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    have t := p k z (Roster.ticks k::r)
    rw [decIndex _ _ e] at t
    have g : Good (space u) (SurveyVotes.unit a b)
        (row s (Direct.word s.width k) z (Roster.ticks k::r)) (desk s k (f k::z) r) :=
      ⟨Runs.grow t (monotoneClock (step a b).clock (paid h l))⟩
    have v := once (row s (Direct.word s.width k) z []) (Roster.ticks k) r g
    have x : (f k::z).length+k ≤ u := by rw [List.length_cons,Nat.succ_add]; exact l
    have j := v.append (ih x (Nat.le_of_succ_le e))
    rw [Nat.add_comm 1] at j
    exact j
#print axioms shift
#print axioms vectorEq
#print axioms walk
end SatReview.Gen.Hist.VM.SurveyVotes
