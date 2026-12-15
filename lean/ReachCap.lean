import SelectResidues
namespace SatReview.Gen.Hist
open Names
variable {A x y z k B : Nat} {d base : Input} {g : CNF base.n} {p : Rule} {a : Answers}

theorem addRound (h : Descent A k x y) (step : y+A*z ≤ A*y) (two : 2 ≤ z) :
    Descent A (k+1) x z := by
  induction h with
  | nil => exact Descent.more step two (Descent.nil _)
  | more u v _ ih => exact Descent.more u v (ih step)

-- The quantitative premise is required only while the previously stored
-- history is shorter than the advertised budget.
def Within (B : Nat) (p : Rule) (a : Answers) (base : Input) :=
  ∀ d, Reach p a base d → d.maps.length < cap B base → threshold d ≤ d.limit →
    Pace B d.r (p d (a d)).fst (p d (a d)).snd d.limit

theorem reachableDescent (l : Legal base g) (start : base.maps = [])
    (pos : 0 < B) (short : Within B p a base) (h : Reach p a base d) :
    Descent (B+B) d.maps.length (2^base.n) d.limit := by
  induction h with
  | init =>
    rw [startSize l start,start]
    exact Descent.nil _
  | next h ask ih =>
    have lt := callCap (Nat.lt_of_lt_of_le pos (Nat.le_add_right B B)) base.n ih (twoInitial base)
    have u := short _ h lt ask
    exact addRound ih (budgetDrop u) (twoLeft u)

theorem withinCap (l : Legal base g) (start : base.maps = [])
    (pos : 0 < B) (short : Within B p a base) (h : Reach p a base d) :
    d.maps.length < cap B base :=
  callCap (Nat.lt_of_lt_of_le pos (Nat.le_add_right B B)) base.n
    (reachableDescent l start pos short h) (twoInitial base)

theorem fastWithin (l : Legal base g) (start : base.maps = [])
    (pos : 0 < B) (short : Within B p a base) : Fast B p a base :=
  fun _ h => short _ h (withinCap l start pos short h)

#print axioms addRound
#print axioms reachableDescent
#print axioms withinCap
#print axioms fastWithin
end SatReview.Gen.Hist
