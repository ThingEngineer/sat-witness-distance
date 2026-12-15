import BypassFinal
namespace SatReview.Gen.Hist.VM.Scale
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def addBudget : Budget addTime :=
  together (together (lin 4 3) (lin 2 1))
    (together ((Budget.fixed 2).mul (together Budget.size (Budget.fixed 1))) (Budget.fixed 1))

def productCode : Forge.Block :=
  ⟨Selector.multiply,_,together ((together (together (Budget.fixed 1)
    (together addBudget (Budget.fixed 1))) (Budget.fixed 1)).mul Budget.size) (Budget.fixed 1)⟩

theorem wordProduct (q n : Nat) :
    times (Forge.binary q) n [] = Forge.binary (q*n) := by
  apply tidyUnique (timesTidy (cleanDigits (Nat.le_refl q)) (show tidy [] from True.intro) n)
    (cleanDigits (Nat.le_refl _))
  rw [timesVal,digitsVal (Nat.le_refl q),digitsVal (Nat.le_refl (q*n))]; rfl

theorem productOk {d : Nat} (q n : Nat) (r : Bank) (h : (Forge.binary q).length+n ≤ d) :
    Good d productCode (Forge.binary q::[]::[]::[]::tally n::[]::r)
      (Forge.binary q::Forge.binary (q*n)::[]::[]::[]::tally n::r) := by
  have u := (Selector.multiplyRun ⟨[],[],[],[]⟩ (Forge.binary q) [] n 0 r d _
    (Nat.le_refl _) (Nat.zero_le _) h).grow
      (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_left _ _) h)))
  rw [wordProduct] at u
  exact ⟨u⟩
#print axioms wordProduct
#print axioms productOk
end SatReview.Gen.Hist.VM.Scale
