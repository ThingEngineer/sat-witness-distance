import CacheLoss
import Targets
namespace SatReview.Gen.Hist
open Names
variable {d base : Input} {p : Rule} {a : Answers}

theorem reachLayout (o : LayoutOK base) (h : Reach p a base d) : LayoutOK d := by
  induction h with
  | init => exact o
  | next _ _ ih => exact ⟨ih.axis,ih.pos,ih.fits⟩

def answersOf (m : Program) : Answers :=
  answer (fun n g => output m (putCNF g []) [] n)
def driver (bar : Input → Nat) := selectRule (cut cachedLoss bar)

-- The two outstanding numerical estimates for ordinary width-three queries.
structure Estimates (B : Nat) (bar : Input → Nat) (r : Radius)
    (d : Input) (z : Word (owners d).length) : Prop where
  mass : massBound B (cut cachedLoss bar) d z
  gap : ∃ s, slackEnough r (owners d).length s ∧
    (owners d).length + s + errorCap d ≤ bar d

def Sufficient (B : Nat) (bar : Input → Nat) (r : Radius) (base : Input) :=
  ∀ a d, Reach (driver bar) a base d → d.maps.length < cap B base →
    threshold d ≤ d.limit → ∀ z, Estimates B bar r d z

variable {B : Nat} {bar : Input → Nat} {r : Radius} {g : CNF base.n}

theorem supplied (o : LayoutOK base) (est : Sufficient B bar r base) (m : Program)
    (ok : ∀ n g, ordinary3 n g → Has g → Close r g (output m (putCNF g []) [] n)) :
    Conditions B cachedLoss bar r (fun n g => output m (putCNF g []) [] n) base := by
  intro d h short ask
  have q := est (answersOf m) d h short ask (answersOf m d)
  exact ⟨q.mass,fun t _ => cachedCorrect (reachLayout o h) _ t,q.gap,
    ok _ _ (compiledWidth d)⟩

def correctOn (m : Program) (r : Radius) :=
  ∀ n g, ordinary3 n g → Has g → Close r g (output m (putCNF g []) [] n)

theorem concreteReduction (l : Legal base g) (o : LayoutOK base)
    (start : base.maps = []) (pos : 0 < B) (est : Sufficient B bar r base)
    (m : Program) (ok : correctOn m r) :
    (finalState B (driver bar) (answersOf m) base).maps.length < cap B base ∧
    (finalState B (driver bar) (answersOf m) base).limit < threshold base ∧
    ((∃ w, solve B (driver bar) (answersOf m) base g = some w) ↔ Has g) :=
  oracleReduction l o start pos (supplied o est m ok)

-- Choose one program before any of the source instances or their parameters.
theorem uniformReduction (approx : Deterministic ordinary3 r) :
    ∃ m : Program, correctOn m r ∧
    ∀ (base : Input) (g : CNF base.n) (B : Nat) (bar : Input → Nat),
      Legal base g → LayoutOK base → base.maps = [] → 0 < B → Sufficient B bar r base →
      (finalState B (driver bar) (answersOf m) base).maps.length < cap B base ∧
      (finalState B (driver bar) (answersOf m) base).limit < threshold base ∧
      ((∃ w, solve B (driver bar) (answersOf m) base g = some w) ↔ Has g) := by
  cases approx with
  | intro m ok =>
    exact ⟨m,ok,fun _ _ _ _ l o start pos est => concreteReduction l o start pos est m ok⟩

#print axioms reachLayout
#print axioms supplied
#print axioms concreteReduction
#print axioms uniformReduction
end SatReview.Gen.Hist
