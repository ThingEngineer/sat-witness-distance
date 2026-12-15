import DecisionCost
namespace SatReview.Gen.Hist.VM.Attempt
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def raiseReg : Ins → Ins
  | .put i v j => .put (i+4) v j
  | .take i e z o => .take (i+4) e z o
  | .flip z o => .flip z o
  | .halt v => .halt v

def framed (s : Config) : Config := ⟨s.pc,arena s.data⟩

variable {P : Listing} {s u : Config} {n : Nat}
theorem lookup {i : Nat} {op : Ins} (h : At P i op) :
    At (P.map raiseReg) i (raiseReg op) := by
  induction P generalizing i with
  | nil => cases i <;> cases h
  | cons a P ih =>
    cases i with
    | zero =>
      have e : some a = some op := h
      cases e
      rfl
    | succ i => exact ih h

theorem frame (a : Route P s n u) : Route (P.map raiseReg) (framed s) n (framed u) := by
  induction a with
  | stay => exact Route.stay _
  | one h =>
    cases h with
    | put xs x ys e => exact Route.one (Step.put (arena xs) x ys (lookup e))
    | take xs x ys e => exact Route.one (Step.take (arena xs) x ys (lookup e))
  | join _ _ ih jh => exact ih.join jh
  | weaken _ l ih => exact ih.weaken l

theorem frameRuns {x y : Bank} (h : Runs P x n y) :
    Runs (P.map raiseReg) (arena x) n (arena y) := by
  unfold Runs
  rw [mapLen]
  exact frame h
#print axioms lookup
#print axioms frame
#print axioms frameRuns
end SatReview.Gen.Hist.VM.Attempt
