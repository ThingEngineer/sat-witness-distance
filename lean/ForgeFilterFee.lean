import ForgeRingFee
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem seekPrice (i j : Nat) : price (seek i j) = ⟨118,1⟩ := rfl
theorem threePrice (f : Bool → Bool → Bool) (last : Bool) (a b c : Block)
    (p : price a = ⟨118,1⟩) (q : price b = ⟨118,1⟩) (r : price c = ⟨118,1⟩) :
    price (tripleTest f last a b c) = ⟨385,1⟩ := by
  unfold tripleTest apply2
  rw [seqC,seqC,seqC,seqC,seqC,seqC,p,q,r]
  rfl
theorem subPrice (i j : Nat) : price (subset i j) = ⟨385,1⟩ :=
  threePrice _ _ _ _ _ (seekPrice _ _) (seekPrice _ _) (seekPrice _ _)
theorem testPrice : price matchBoth = ⟨780,1⟩ := by
  rw [matchBoth,apply2,seqC,seqC,subPrice,subPrice]
  rfl
theorem visitPrice : price visit = ⟨836,1⟩ := by
  rw [visit,seqC,seqC,seqC,seqC,testPrice]
  rfl
theorem detectPrice : price detect = ⟨891,2⟩ := by
  rw [detect,seqC,seqC,seqC,seqC,mulC,mulC,visitPrice]
  rfl
theorem insertPrice : price insertNew = ⟨939,2⟩ := by
  rw [insertNew,seqC,seqC,seqC,detectPrice]
  rfl
theorem filterPrice : price filterCode = ⟨943,3⟩ := by
  rw [filterCode,seqC,mulC,insertPrice]
  rfl
#print axioms seekPrice
#print axioms threePrice
#print axioms subPrice
#print axioms testPrice
#print axioms visitPrice
#print axioms detectPrice
#print axioms insertPrice
#print axioms filterPrice
end SatReview.Gen.Hist.VM.Forge
