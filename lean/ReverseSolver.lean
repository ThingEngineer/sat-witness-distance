import ReversePadding
namespace SatReview.Gen.Hist.VM.Reverse
open Names Iso Aff
theorem deterministic (u : Uniform) (h : PEqNP) : Deterministic ordinary3 Half := by
  cases (h satLanguage).mpr satInNP with
  | intro m hm =>
    cases u m 1 with
    | intro P v =>
      cases v with
      | intro k w =>
        cases w with
        | intro c a =>
          let C := (BoostSAT.fee m 1).clock
          let M := OutputLaw.driver C c P k
          refine ⟨M,?_⟩
          intro n g z y
          apply SelfReduce.outputClose
          rw [OutputLaw.empty (a n g z)]
          let L := (putCNF g []).length
          cases Nat.le.dest ((BoostSAT.fee m 1).covers L) with
          | intro j e =>
            have p := truncate m 1 g (tally ((BoostSAT.fee m 1).clock.bound L))
            apply Eq.trans p.symm
            rw [← e,(BoostSAT.zeros _ _).left]
            exact BoostSAT.exact m hm 1 g z y

theorem strong (u : Uniform) (h : RPEqNP) (d : Nat) :
    ∃ M : Program, ∀ n g, ordinary3 n g → Has g → Meets M n g (2^n*d) := by
  cases (h satLanguage).mpr satInNP with
  | intro m hm =>
    cases u m d with
    | intro P v =>
      cases v with
      | intro k w =>
        cases w with
        | intro c a =>
          refine ⟨OutputLaw.driver (BoostSAT.fee m d).clock c P k,?_⟩
          intro n g z y
          apply certified
          exact OutputLaw.transfer (a n g z) (fun x => eval (readBit x) g) _
            (padded m hm d g z y)
#print axioms deterministic
#print axioms strong
end SatReview.Gen.Hist.VM.Reverse
