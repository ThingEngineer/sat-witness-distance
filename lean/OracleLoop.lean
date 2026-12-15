import RadiusBudget
namespace SatReview.Gen.Hist
open Names
abbrev Approx := (n : Nat) → CNF n → Word n
def answer (oracle : Approx) : Answers := fun d => oracle _ (formula d)
abbrev Forecast := (d : Input) → Word (owners d).length → Nat → Nat
def cut (F : Forecast) (bar : Input → Nat) : Keep :=
  fun d z t => decide (F d z t ≤ bar d)

structure Certified (B : Nat) (F : Forecast) (bar : Input → Nat) (r : Radius)
    (oracle : Approx) (d : Input) : Prop where
  mass : massBound B (cut F bar) d (answer oracle d)
  loss : ∀ t, t < 2^d.r → predicts d (answer oracle d) t (F d (answer oracle d) t)
  gap : ∃ s, slackEnough r (owners d).length s ∧
    (owners d).length + s + errorCap d ≤ bar d
  close : Has (formula d) → Close r (formula d) (answer oracle d)

variable {B : Nat} {F : Forecast} {bar : Input → Nat} {r : Radius}
  {oracle : Approx} {base d : Input} {g : CNF base.n}

theorem cutMargin (c : Certified B F bar r oracle d) {s : Nat}
    (gap : (owners d).length + s + errorCap d ≤ bar d) :
    margins (cut F bar) d (answer oracle d) s := by
  intro t lt gone
  refine ⟨_,c.loss t lt,?_⟩
  cases Nat.lt_or_ge (bar d) (F d (answer oracle d) t) with
  | inl u => exact Nat.lt_of_le_of_lt gap u
  | inr ge =>
    have yes : cut F bar d (answer oracle d) t = true := decide_eq_true ge
    rw [gone] at yes
    cases yes

def Conditions (B : Nat) (F : Forecast) (bar : Input → Nat) (r : Radius)
    (oracle : Approx) (base : Input) :=
  ∀ d, Reach (selectRule (cut F bar)) (answer oracle) base d →
    d.maps.length < cap B base → threshold d ≤ d.limit →
      Certified B F bar r oracle d

theorem cutWithin (h : Conditions B F bar r oracle base) :
    Within B (selectRule (cut F bar)) (answer oracle) base := by
  intro d reach short ask
  have m := (h d reach short ask).mass
  exact selectedPace ask m.left m.right

theorem cutSafe (l : Legal base g) (start : base.maps = []) (pos : 0 < B)
    (h : Conditions B F bar r oracle base) :
    Safe (selectRule (cut F bar)) (answer oracle) base := by
  intro d reach ask
  have c := h d reach (withinCap l start pos (cutWithin h) reach) ask
  cases c.gap with
  | intro s hs =>
    exact ⟨s,fromMargins (cutMargin c hs.right),
      fun yes => explainsRadius d _ hs.left (c.close yes)⟩

theorem oracleReduction (l : Legal base g) (o : LayoutOK base)
    (start : base.maps = []) (pos : 0 < B) (h : Conditions B F bar r oracle base) :
    let rule := selectRule (cut F bar)
    let a := answer oracle
    (finalState B rule a base).maps.length < cap B base ∧
    (finalState B rule a base).limit < threshold base ∧
    ((∃ w, solve B rule a base g = some w) ↔ Has g) :=
  boundedReduction l o start pos (fastWithin l start pos (cutWithin h))
    (cutSafe l start pos h)

#print axioms cutMargin
#print axioms cutWithin
#print axioms cutSafe
#print axioms oracleReduction
end SatReview.Gen.Hist
