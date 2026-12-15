import ForgeTight
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def spare (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::[]::r
def chargeShift (s : Nat) := shiftTime s s s
def shiftBudget : Budget chargeShift :=
  let j := lin 2 1
  together j (together j (together j (together j (together j j))))

theorem shiftBound {a b c s : Nat} (h : a ≤ s) (v : b ≤ s) (w : c ≤ s) :
    shiftTime a b c ≤ chargeShift s := by
  have u := Nat.succ_le_succ (Nat.mul_le_mul_left 2 h)
  have i := Nat.succ_le_succ (Nat.mul_le_mul_left 2 v)
  have j := Nat.succ_le_succ (Nat.mul_le_mul_left 2 w)
  exact Nat.add_le_add u (Nat.add_le_add u (Nat.add_le_add i (Nat.add_le_add i (Nat.add_le_add j j))))

theorem relocateOk (x : Input) (r : Bank) :
    let y := arena (result x r)
    Runs relocateRows y (shiftBudget.clock.bound (pack y).length)
      (waiting (compact x) [] (spare r)) := by
  let a := efficient x
  let b := tally a.positions
  let c := tally a.triples
  let z : Bank := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
  have p := packedTail [[],[],[],[]] (a.data::b::c::z)
  have u := frameFits a.data (b::c::z)
  have h := frameFits b (c::z)
  have e := Nat.le_trans u.right p
  have k := shiftBound (Nat.le_trans u.left p) (Nat.le_trans h.left e)
    (Nat.le_trans (frameFits c z).left (Nat.le_trans h.right e))
  have t := (shiftOk a.data b c z).grow (Nat.le_trans k (shiftBudget.covers _))
  dsimp only
  rw [← efficientExact]
  exact t
#print axioms shiftBound
#print axioms relocateOk
end SatReview.Gen.Hist.VM.Forge
