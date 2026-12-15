import ReviseBits
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem unique {a : Bits} {i : Nat} (l : tidy a) (e : Selector.val a = i) :
    a = Forge.binary i :=
  tidyUnique l (cleanDigits (Nat.le_refl _)) (e.trans (binValue i).symm)
theorem splitAtWidth (w n : Nat) (h : 2^w ≤ n) :
    ∃ a : Bits, Forge.binary n = a++Forge.binary (n/2^w) ∧
      a.length = w ∧ norm a = Forge.binary (n%2^w) := by
  have u := valUpper (Forge.binary n)
  rw [binValue] at u
  have g : w ≤ (Forge.binary n).length := by
    cases Nat.lt_or_ge (Forge.binary n).length w with
    | inr e => exact e
    | inl e => exact False.elim (Nat.not_le_of_gt u (Nat.le_trans (powMono (Nat.le_of_lt e)) h))
  match cut g (cleanDigits (Nat.le_refl n)) with
  | ⟨a,b,e,l,t⟩ =>
    have v := binValue n
    rw [e,joinValue,l,Nat.add_comm] at v
    have s := valUpper a
    rw [l] at s
    have q := qrAt (powPos w) s v
    exact ⟨a,e.trans (congrArg (fun y => a++y) (unique t q.left)),l,
      unique (canon a).left ((canon a).right.trans q.right)⟩
theorem exactLimit (q n m : Nat) :
    times (Forge.binary q) n (Forge.binary m) = Forge.binary (n*q+m) := by
  apply unique (timesTidy (cleanDigits (Nat.le_refl q)) (cleanDigits (Nat.le_refl m)) n)
  rw [timesVal,digitsVal (Nat.le_refl q),digitsVal (Nat.le_refl m),Nat.mul_comm]
#print axioms unique
#print axioms splitAtWidth
#print axioms exactLimit
end SatReview.Gen.Hist.VM.Revise
