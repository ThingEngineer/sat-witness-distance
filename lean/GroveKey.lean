import DividerInitial
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def evenKey (i : Nat) := Forge.binary (2*i)
theorem evenForm {i : Nat} (h : 0 < i) : evenKey i = false :: Forge.binary i := by
  have t : tidy (false::Forge.binary i) := by
    refine ⟨cleanDigits (Nat.le_refl i),?_⟩
    intro z
    have e := binValue i
    rw [z] at e
    exact False.elim (Nat.not_le_of_gt h (Nat.le_of_eq e.symm))
  apply tidyUnique (cleanDigits (Nat.le_refl (2*i))) t
  show Selector.val (Forge.binary (2*i)) = bit false + 2*Selector.val (Forge.binary i)
  rw [binValue,binValue]
  exact (Nat.zero_add _).symm

theorem oddForm {i : Nat} (h : 0 < i) : valKey i = true :: Forge.binary i := by
  have e : up (evenKey i) = valKey i := upBinary (2*i)
  rw [evenForm h] at e
  exact e.symm

def toAux := eat 1 ;; put 1 false
theorem toAuxOk (d i : Nat) (hi : 0 < i) (g : Bits) (r : Bank) :
    Good d toAux (g::valKey i::r) (g::evenKey i::r) := by
  rw [evenForm hi,oddForm hi]
  exact (dropBit d [g] (Forge.binary i) r true).next (write d [g] _ r false)

theorem evenShort {d i : Nat} (h : K i ≤ d) : (evenKey i).length ≤ d :=
  Nat.le_trans (binSize _) (Nat.le_of_succ_le h)
#print axioms evenForm
#print axioms oddForm
#print axioms toAuxOk
#print axioms evenShort
end SatReview.Gen.Hist.VM.Grove
