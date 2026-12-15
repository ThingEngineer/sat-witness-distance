import SelectMinimum
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
set_option maxRecDepth 8192

theorem widthCertificate (d k : Nat) (l : 2^k < Walsh.targetRows d)
    (u : Walsh.targetRows d ≤ 2^(k+1)) : Walsh.addressWidth d = k+1 := by
  have e := Walsh.leastWidth d
  apply Nat.le_antisymm
  · cases Nat.lt_or_ge (k+1) (Walsh.addressWidth d) with
    | inl a => exact False.elim (Nat.not_le_of_gt (e.right _ a) u)
    | inr a => exact a
  · cases Nat.lt_or_ge k (Walsh.addressWidth d) with
    | inl a => exact a
    | inr a => exact False.elim (Nat.not_le_of_gt l (Nat.le_trans e.left (powMono a)))

theorem atGeneral :
    Walsh.addressBits (Walsh.dimension 352393887745 0) (Walsh.sideLength twoThirds) =
      352393887745 := by
  have l := widthCertificate (Walsh.dimension 352393887745 0) 921 (by decide) (by decide)
  rw [Walsh.addressBits,l]
  rfl

theorem atAffine :
    Walsh.addressBits (Walsh.dimension 367682125825 735364251650) (Walsh.sideLength twoThirds) =
      367682125825 := by
  have l := widthCertificate (Walsh.dimension 367682125825 735364251650) 961 (by decide) (by decide)
  rw [Walsh.addressBits,l]
  rfl

theorem generalSharp (b : Bits) :
    run (machine (Walsh.sideLength twoThirds)) (putCNF ([] : CNF 352393887745) []) b =
      (true,[true]) :=
  (runDecision _ _ _).left.mpr (Nat.le_of_eq atGeneral)

theorem affineSharp (a b : Bits) :
    let f := encode ([] : CNF 183841062912) 1 a
    vars 183841062912 1 = 367682125825 ∧ f.length = 735364251650 ∧
    run (machine (Walsh.sideLength twoThirds)) (putCNF f []) b = (true,[true]) := by
  have e : (encode ([] : CNF 183841062912) 1 a).length = 735364251650 :=
    encodeSize _ _ _
  refine ⟨rfl,e,(runDecision _ _ _).left.mpr ?_⟩
  unfold fitsAddress
  rw [e]
  exact Nat.le_of_eq atAffine
#print axioms widthCertificate
#print axioms atGeneral
#print axioms atAffine
#print axioms generalSharp
#print axioms affineSharp
end SatReview.Gen.Hist.VM.Selector
