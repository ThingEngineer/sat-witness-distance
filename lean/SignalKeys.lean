import SurveyMachine
namespace SatReview.Gen.Hist.VM.Signal
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def digit (i : Nat) := Forge.binary (2*i)
theorem evenKey {i : Nat} (p : 0 < i) :
    digit i = false::Forge.binary i := by
  apply tidyUnique (cleanDigits (Nat.le_refl _))
  · refine ⟨cleanDigits (Nat.le_refl _),?_⟩
    intro h
    have k := binValue i
    rw [h,Selector.val] at k
    rw [← k] at p
    cases p
  · rw [digitsVal (Nat.le_refl (2*i)),Selector.val,binValue]
    exact (Nat.zero_add _).symm
theorem oddKey {i : Nat} (p : 0 < i) :
    valKey i = true::Forge.binary i := by
  have t := upBinary (2*i)
  rw [← show digit i = Forge.binary (2*i) from rfl,evenKey p] at t
  exact t.symm
def zeroBit := eat 1 ;; put 1 false
theorem lower (d : Nat) {i : Nat} (p : 0 < i) (g : Bits) (r : Bank) :
    Good d zeroBit (g::valKey i::r) (g::digit i::r) := by
  rw [oddKey p,evenKey p]
  exact (dropBit d [g] (Forge.binary i) r true).next (write d [g] _ r false)
def bump := increment 1 ;; increment 1
theorem bumpOk {d i : Nat} (l : 2*(i+1) ≤ d) (g : Bits) (r : Bank) :
    Good d bump (g::digit i::r) (g::digit (i+1)::r) := by
  rw [digit,digit,Nat.mul_succ]
  rw [Nat.mul_succ] at l
  exact (incrementOk (Nat.le_of_succ_le (Nat.le_of_succ_le l)) [g] r).next
    (incrementOk (Nat.le_of_succ_le l) [g] r)
#print axioms evenKey
#print axioms oddKey
#print axioms lower
#print axioms bumpOk
end SatReview.Gen.Hist.VM.Signal
