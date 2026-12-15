import OracleLedger
namespace SatReview.Gen.Hist.VM
open Names
def noCoins : Clock := ⟨0,0⟩

def DetImplementation (s L : Nat) (b : Block) (m : Program) :=
  ∃ G k d, ∃ (out : Bits → Bits), Produces noCoins G k d (fun x _ => out x) ∧
    ∀ n (g : CNF n), Width g → ∀ z, classRecover s L b g m = some z →
      out (putCNF g []) = serialize n (extend n z)

theorem detVerifier {G : Listing} {k : Nat} {d : Clock} {out : Bits → Bits}
    (a : Produces noCoins G k d (fun x _ => out x))
    (x : Bits) : accepts (driverMachine noCoins G k d) x [] ↔ checkBit x (out x) = true := by
  cases (driverLaw a x).image _ (Nat.le_refl _) [] with
  | intro b e =>
    have h : (run (driverMachine noCoins G k d) x []).fst = checkBit x (out x) := e.right
    unfold accepts
    rw [h]
    exact Iff.rfl

theorem deterministicMachine {α : Exponent} {s L : Nat} {b : Block} {m : Program}
    (a : ClassFamily α s L b) (h : classCorrect m (Beyond α))
    (impl : DetImplementation s L b m) : InP satLanguage := by
  cases impl with
  | intro G u =>
    cases u with
    | intro k v =>
      cases v with
      | intro d z =>
        cases z with
        | intro out e =>
          refine ⟨driverMachine noCoins G k d,?_⟩
          intro x
          constructor
          · intro sat
            cases sat with
            | intro n u =>
              cases u with
              | intro g y =>
                have w := y.right.left
                cases (a.complete n g w m h).mpr y.right.right with
                | intro v r =>
                  apply (detVerifier e.left x).mpr
                  rw [y.left,e.right n g w v r]
                  exact (onAssignment g v []).mpr ⟨w,a.sound n g m v r⟩
          · exact fun acc => driverSound e.left x [] acc

def DetLocal (α : Exponent) :=
  ∀ m, classCorrect m (Beyond α) → ∀ s L b, ClassFamily α s L b → DetImplementation s L b m

theorem detRuntime {α : Exponent} (d : DetLocal α) (h : Deterministic restricted3 (Beyond α)) :
    InP satLanguage := by
  cases h with
  | intro m a =>
    cases restrictedFamily α with
    | intro s u =>
      cases u with
      | intro L v =>
        cases v with
        | intro b z => exact deterministicMachine z a (d m a s L b z)

theorem detHardWithRuntime {α : Exponent} (c : Complete satLanguage) (d : DetLocal α)
    (h : Deterministic restricted3 (Beyond α)) : PEqNP :=
  (deterministicCharacterization c).mpr (detRuntime d h)
#print axioms detVerifier
#print axioms deterministicMachine
#print axioms detRuntime
#print axioms detHardWithRuntime
end SatReview.Gen.Hist.VM
