import PositiveTape
namespace SatReview.Gen.Hist.VM
open Names
theorem verifierCharacterization (m : Program) (x : Bits) :
    (∃ w : Bits, w.length ≤ m.clock.bound x.length ∧ accepts (verifier m.code) (paired x w) []) ↔
    ∃ b : Bits, b.length = fuel m x ∧ accepts m x b := by
  constructor
  · intro h
    cases h with
    | intro w u =>
      have v := u.right
      unfold accepts at v
      rw [verifierEq] at v
      cases Nat.le.dest u.left with
      | intro d e =>
        have y := extendAccept m.code w (tally d) _ v
        rw [tallyLen,e] at y
        exact ⟨w++tally d,by rw [lenCat,tallyLen]; exact e,y⟩
  · intro h
    cases h with
    | intro b u =>
      refine ⟨b,Nat.le_of_eq u.left,?_⟩
      unfold accepts
      rw [verifierEq,u.left]
      exact u.right

theorem rpInNP (L : Language) (h : InRP L) : InNP L := by
  cases h with
  | intro m r =>
    refine ⟨verifier m.code,m.clock,?_⟩
    intro x
    constructor
    · intro l
      exact (verifierCharacterization m x).mpr (winningTape ((r x).left l))
    · intro u
      cases (verifierCharacterization m x).mp u with
      | intro b v => exact (r x).right b v.left v.right

theorem rpEqOfContainment (h : ∀ L, InNP L → InRP L) : RPEqNP :=
  fun L => ⟨rpInNP L,h L⟩
#print axioms verifierCharacterization
#print axioms rpInNP
#print axioms rpEqOfContainment
end SatReview.Gen.Hist.VM
