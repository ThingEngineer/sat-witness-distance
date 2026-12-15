import SliceTape
namespace SatReview.Gen.Hist.VM
open Names
open Iso Iso.Budget

theorem takeAtMost (b : Bits) (n : Nat) : (b.take n).length ≤ n := by
  induction n generalizing b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases b with
    | nil => exact Nat.zero_le _
    | cons _ t => exact Nat.succ_le_succ (ih t)

def sliceTime (n : Nat) :=
  countTime n n + (3*((n+1)*(n+1))+1) + (2*((n+1)*(n+1))+1) + (2*n+1)

def sliceBudget : Budget sliceTime :=
  let s := Budget.size
  let two := ((fixed 2).mul s).add (fixed 1)
  let five := ((fixed 5).mul s).add (fixed 4)
  let cost := (two.add five).add ((((fixed 2).add five).mul s).add (fixed 1))
  let a := (s.add (fixed 1)).sq
  ((cost.add (((fixed 3).mul a).add (fixed 1))).add (((fixed 2).mul a).add (fixed 1))).add two

theorem countBound {m j n : Nat} (a : m ≤ n) (b : j ≤ n) : countTime m j ≤ countTime n n := by
  have l := Nat.add_le_add_right (Nat.mul_le_mul_left 5 a) 4
  exact Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 b)) l)
    (Nat.succ_le_succ (Nat.mul_le_mul (Nat.add_le_add_left l 2) b))

def sliced (p : Nat) (x a b : Bits) (j : Nat) (r : Bank) : Config :=
  ⟨p,x::a::b::tally j::[]::[]::r⟩

theorem sliceRun (x b : Bits) (j : Nat) (h : j ≤ leading x) (r : Bank) :
    let d := lengthFor x j
    Route sliceBlock (sliceStart x b j r) (sliceTime x.length)
      (sliced 20 x (b.take d) (b.drop d) j r) := by
  let d := lengthFor x j
  have a := countHash x b j r
  have u := sliceRead x b [] d (tally j::r)
  have v := sliceReturn x (b.drop d) (rev (b.take d) []) [] (tally j::r)
  rw [revLen,List.length_nil,Nat.add_zero,undo] at v
  have l := leadingLe x
  have y := Nat.le_trans h l
  have m := Nat.mul_le_mul (Nat.succ_le_succ l) (Nat.succ_le_succ y)
  exact (((a.join u).join v).join (levelBack x (b.take d) (b.drop d) j 0 r)).weaken
    (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (countBound l y) (Nat.succ_le_succ (Nat.mul_le_mul_left 3 m)))
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_trans (takeAtMost b d) m))))
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 y)))
#print axioms takeAtMost
#print axioms countBound
#print axioms sliceRun
end SatReview.Gen.Hist.VM
