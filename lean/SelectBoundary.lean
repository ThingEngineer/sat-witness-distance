import SelectEquality
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
theorem queryBelow {q : Chance} (m : Program) {n : Nat} (g : CNF n) (j : Nat) (a b : Bits)
    (l : vars n (j+1) < 367682125825) :
    let f := encode g (j+1) a
    run (machine (Walsh.sideLength q)) (putCNF f []) b = (true,[false]) ∧
    Walsh.uniformCoins q m (vars n (j+1)) f = 0 := by
  have e : ¬ fitsAddress q (encode g (j+1) a) := fun t =>
    Nat.not_le_of_gt l (minimumQuery g j a t)
  exact ⟨(runDecision _ _ _).right.mpr e,(directLaw q m _ e).right.left⟩

theorem sharpRequest (a b z : Bits)
    (h : a.length = hashBits 183841062912 1) :
    let x := request ([] : CNF 183841062912) 0 a
    run (machine (Walsh.sideLength twoThirds)) (run queryMachine x b).snd z = (true,[true]) := by
  have t := queryExact ([] : CNF 183841062912) 0 a b (Nat.zero_le _) (Nat.le_of_eq h)
  dsimp only
  rw [t]
  exact (affineSharp a z).right.right

set_option maxRecDepth 8192

theorem countNeighbors :
    ¬ fitsCount twoThirds 352393887744 0 ∧ fitsCount twoThirds 352393887745 0 ∧
      fitsCount twoThirds 352393887746 0 := by
  have e := widthCertificate (Walsh.dimension 352393887746 0) 921 (by decide) (by decide)
  refine ⟨fun t => Nat.not_le_of_gt (Nat.lt_succ_self _) (minimumAny t),Nat.le_of_eq atGeneral,?_⟩
  unfold fitsCount
  rw [Walsh.addressBits,e]
  exact Nat.le_succ 352393887745

theorem queryNeighbors :
    ¬ fitsCount twoThirds 367682125823 735364251646 ∧
      fitsCount twoThirds 367682125825 735364251650 ∧
      fitsCount twoThirds 367682125827 735364251654 := by
  have e := widthCertificate (Walsh.dimension 367682125827 735364251654) 961 (by decide) (by decide)
  refine ⟨fun t => Nat.not_le_of_gt (show 367682125823 < 367682125825 by decide)
    (minimumDense t (Nat.le_refl _)),Nat.le_of_eq atAffine,?_⟩
  unfold fitsCount
  rw [Walsh.addressBits,e]
  exact (show 367682125825 ≤ 367682125827 by decide)
#print axioms queryBelow
#print axioms sharpRequest
#print axioms countNeighbors
#print axioms queryNeighbors
end SatReview.Gen.Hist.VM.Selector
