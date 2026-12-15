import ClassTraffic
namespace SatReview.Gen.Hist
open Names
variable {n s L : Nat} {g : CNF n} {b : Block} {α : Exponent}

structure ClassFamily (α : Exponent) (s L : Nat) (b : Block) : Prop where
  ordinary : DeterministicFamily α s L b
  sound : ∀ n (g : CNF n) m v, classRecover s L b g m = some v → Sat g v
  complete : ∀ n (g : CNF n), Width g → ∀ m, classCorrect m (Beyond α) →
    ((∃ v, classRecover s L b g m = some v) ↔ Has g)
  traffic : ∀ n (g : CNF n) m, restrictedCharge m (restrictedTranscript s L b g m).fst ≤
    (trafficClock s L m).bound (putCNF g []).length

theorem restrictedFamily (α : Exponent) : ∃ s L b, ClassFamily α s L b := by
  let L := 18+(16*α.a+4*α.b)
  let s := 20+L
  have p : 20 ≤ s := Nat.le_add_right _ _
  have z : L ≤ s := Nat.le_add_left _ _
  have l : 18 ≤ L := Nat.le_add_right _ _
  have f := chooseExponent α l (Nat.le_add_left _ _)
  cases sizedBlock p z with
  | intro b u =>
    have a := makeFamily u.left p z l f
    exact ⟨s,L,b,a,fun _ _ _ _ h => classSound h,
      fun _ _ h => classComplete u.left p z l f h,fun _ => restrictedTrafficBound a⟩

theorem fromRestricted (α : Exponent) (a : Deterministic restricted3 (Beyond α)) :
    ∃ s L b m, ClassFamily α s L b ∧ classCorrect m (Beyond α) ∧
      ∀ n (g : CNF n), Width g → ((∃ v, classRecover s L b g m = some v) ↔ Has g) := by
  cases restrictedFamily α with
  | intro s u =>
    cases u with
    | intro L w =>
      cases w with
      | intro b f =>
        cases a with
        | intro m ok => exact ⟨s,L,b,m,f,ok,fun n g h => f.complete n g h m ok⟩

theorem fromRestrictedHalf (α : Exponent) (a : Deterministic restricted3 Half) :
    ∃ s L b m, ClassFamily α s L b ∧ classCorrect m (Beyond α) ∧
      ∀ n (g : CNF n), Width g → ((∃ v, classRecover s L b g m = some v) ↔ Has g) :=
  fromRestricted α (halfImpliesBeyond _ α a)
#print axioms restrictedFamily
#print axioms fromRestricted
#print axioms fromRestrictedHalf
end SatReview.Gen.Hist
