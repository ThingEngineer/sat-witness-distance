import CharacterMachine
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def dec : Bits → Bits
  | [] => []
  | true::b => false::b
  | false::b => true::dec b
theorem decLen (w : Bits) : (dec w).length = w.length := by
  induction w with
  | nil => rfl
  | cons v _ ih => cases v with
    | false => exact congrArg Nat.succ ih
    | true => rfl
theorem decValue (w : Bits) (p : 0 < Selector.val w) :
    Selector.val w = Selector.val (dec w)+1 := by
  induction w with
  | nil => cases p
  | cons v w ih =>
    cases v with
    | true =>
      rw [dec,valCons,valCons,show bit true = 1 from rfl,show bit false = 0 from rfl,
        Nat.zero_add,Nat.add_comm 1]
    | false =>
      have u : 0 < Selector.val w := by
        cases e : Selector.val w with
        | zero => rw [valCons,e] at p; cases p
        | succ => exact Nat.succ_pos _
      rw [dec,valCons,valCons,ih u,Nat.mul_succ,show bit false = 0 from rfl,
        show bit true = 1 from rfl,Nat.zero_add,Nat.add_comm 1]
def counter (k n : Nat) := Direct.word k (n-1)
theorem first (k : Nat) : counter k (2^k) = ones k := by
  have e := Direct.canonical (ones k)
  rw [(Direct.fullWord k).left] at e
  rw [counter,← (Direct.fullWord k).right]
  exact e
theorem lower (k n : Nat) (p : 0 < n) (h : n < 2^k) :
    dec (Direct.word k n) = counter k n := by
  let w := Direct.word k n
  have m : w.length = k := serializeLength _ _
  have v := decValue w (by rw [Direct.wordVal k n h]; exact p)
  have t := Direct.canonical (dec w)
  rw [decLen,m] at t
  have e : n = Selector.val (dec w)+1 := (Direct.wordVal k n h).symm.trans v
  have u : n-1 = Selector.val (dec w) := by rw [e]; rfl
  rw [counter,u]
  exact t.symm
#print axioms decLen
#print axioms decValue
#print axioms first
#print axioms lower
end SatReview.Gen.Hist.VM.Character
