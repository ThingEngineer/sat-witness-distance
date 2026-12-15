import GroveReturn
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def positive (x : Aux) := x.pos = true
theorem positiveEq {x : Aux} (h : positive x) : x = aux x.id := by
  cases x with
  | mk i b =>
    cases b
    · exact False.elim (Bool.noConfusion h)
    · rfl

theorem layerSigns (s : Bool) (i k : Nat) (xs : Signals) (l : xs.length = k+k) :
    Every positive (level s xs i).value := by
  induction k generalizing xs i with
  | zero =>
    cases xs with
    | nil => exact True.intro
    | cons _ _ => cases l
  | succ k ih =>
    rw [Nat.succ_add,Nat.add_succ] at l
    cases xs with
    | nil => cases l
    | cons x xs =>
      cases xs with
      | nil => cases l
      | cons y xs =>
        rw [(layerFacts s x y xs i).left]
        exact ⟨rfl,ih (i+1) xs (Nat.succ.inj (Nat.succ.inj l))⟩

theorem backOne {d : Nat} (x : Aux) (p : positive x) (h : short d x)
    (i : Nat) (g u v m s : Bits) (r : Bank) :
    Forge.Walk d 8 sendBack 1 (station g i u (signal x v) ++ (m::(true::s)::r))
      (station g i (signal x u) v ++ ((true::m)::s::r)) := by
  rw [positiveEq p]
  exact once (station g i u (signal (aux x.id) v) ++ [m]) s r
    (sendBackOk x.id g (evenKey i) u v m s r h)
#print axioms positiveEq
#print axioms layerSigns
#print axioms backOne
end SatReview.Gen.Hist.VM.Grove
