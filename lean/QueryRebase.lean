import QueryFinish
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Lift a verified listing to scratch registers after an arbitrary prefix.
def offsetReg (k : Nat) : Ins → Ins
  | .put i v p => .put (k+i) v p
  | .take i e l r => .take (k+i) e l r
  | .flip l r => .flip l r
  | .halt b => .halt b
def rebase (k : Nat) (P : Listing) := P.map (offsetReg k)
def protect (w : Bank) (s : Config) := Config.mk s.pc (w++s.data)
variable {P : Listing} {i : Nat} {op : Ins} {s u : Config} {n : Nat}

theorem rebaseAt (k : Nat) (a : At P i op) : At (rebase k P) i (offsetReg k op) := by
  induction P generalizing i with
  | nil => cases i <;> cases a
  | cons x xs ih =>
    cases i with
    | zero =>
      have e : some x = some op := a
      cases e
      rfl
    | succ j => exact ih a

theorem stepSafe (w : Bank) (a : Step P s u) :
    Step (rebase w.length P) (protect w s) (protect w u) := by
  cases a with
  | put xs x ys h =>
    have e := rebaseAt w.length h
    simp only [offsetReg,← lenCat] at e
    have t := Step.put (w++xs) x ys e
    rw [catLaw,catLaw] at t
    exact t
  | take xs x ys h =>
    have e := rebaseAt w.length h
    simp only [offsetReg,← lenCat] at e
    have t := Step.take (w++xs) x ys e
    rw [catLaw,catLaw] at t
    exact t

theorem routeSafe (w : Bank) (a : Route P s n u) :
    Route (rebase w.length P) (protect w s) n (protect w u) := by
  induction a with
  | stay => exact Route.stay _
  | one h => exact Route.one (stepSafe w h)
  | join _ _ l r => exact l.join r
  | weaken _ v h => exact h.weaken v

theorem runSafe {x y : Bank} (w : Bank) (a : Runs P x n y) :
    Runs (rebase w.length P) (w++x) n (w++y) := by
  unfold Runs rebase
  rw [mapLen]
  exact routeSafe w a
#print axioms rebaseAt
#print axioms stepSafe
#print axioms routeSafe
#print axioms runSafe
end SatReview.Gen.Hist.VM.Query
