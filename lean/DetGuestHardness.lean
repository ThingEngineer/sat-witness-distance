import DetGuestExit
namespace SatReview.Gen.Hist.VM.DetGuest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} (P : Fitted.Plan α)
theorem project {p : Program} {x : Bits} {n : Nat} {z : Word n}
    (u : run p x [] = (true,YieldWord.raw (some z))) :
    result p x = serialize n (SatReview.extend n z) := congrArg Prod.snd u

theorem implemented (m : Program) : DetImplementation P.s P.L P.b m := by
  let p := machine P m
  refine ⟨_,_,_,_,producer p,?_⟩
  intro n g w z e
  have u := clocked P m g w []
  unfold YieldWord.answer at u
  rw [e] at u
  exact project (p:=p) (z:=z) u

theorem family : ClassFamily α P.s P.L P.b := by
  have a := makeFamily P.sized P.large P.fit P.low P.margin
  exact ⟨a,fun _ _ _ _ h => classSound h,
    fun _ _ h => classComplete P.sized P.large P.fit P.low P.margin h,
    fun _ => restrictedTrafficBound a⟩

theorem deterministicSAT (h : Deterministic restricted3 (Beyond α)) : InP satLanguage := by
  cases Fitted.available α with
  | intro p =>
    cases h with
    | intro m a => exact deterministicMachine (family p) a (implemented p m)

theorem deterministicHardness (c : Complete satLanguage)
    (h : Deterministic restricted3 (Beyond α)) : PEqNP :=
  (deterministicCharacterization c).mpr (deterministicSAT h)
#print axioms project
#print axioms implemented
#print axioms family
#print axioms deterministicSAT
#print axioms deterministicHardness
end SatReview.Gen.Hist.VM.DetGuest
