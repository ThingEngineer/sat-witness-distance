import TensorGrid
namespace SatReview.Gen.Hist.VM.Tensor
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def capacity (s : Nat) := s+2*(s+4*(s*s))
def allowance : Budget capacity :=
  together Budget.size ((Budget.fixed 2).mul (together Budget.size ((Budget.fixed 4).mul (Budget.size.mul Budget.size))))
def machine : Piece := ⟨code.code,(applyBudget (Forge.price code) allowance).clock⟩
theorem generated {i : Nat} (xs ys : Signals) (g u : Bits) (r : Bank)
    (hx : signed xs) (hy : signed ys) (p : i ≤ g.length) :
    Executes machine (Tensor.entry xs ys i g u r) (result xs ys i g u r) := by
  let x := Tensor.entry xs ys i g u r
  let s := Flow.mass x
  have t : i ≤ s := Nat.le_trans p (Flow.field (x:=x) (.head _))
  have a : (outputBits xs []).length ≤ s := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have b : (outputBits ys []).length ≤ s := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have h := Nat.mul_le_mul (Nat.le_trans (outputBounds xs []).left a)
    (Nat.le_trans (outputBounds ys []).left b)
  have l : 2*(patch xs ys i).next ≤ capacity s := by
    rw [patchSize _ _ _]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add t (Nat.mul_le_mul_left 4 h))) (Nat.le_add_left _ _)
  have w : s ≤ capacity s := Nat.le_add_right _ _
  have m := complete xs ys g u r hx hy (Nat.le_trans a w) (Nat.le_trans b w) l
  exact m.sound.grow (Nat.le_trans (code.paid.covers (capacity s))
    ((applyBudget (Forge.price code) allowance).covers s))
theorem exact {i : Nat} (xs ys : Signals) (g u : Bits) (r : Bank)
    (hx : signed xs) (hy : signed ys) (p : i ≤ g.length) (coins : Bits) :
    run (Flow.program machine) (VM.pack (arena (Tensor.entry xs ys i g u r))) coins =
      (true,VM.pack (arena (result xs ys i g u r))) :=
  Flow.execute (generated xs ys g u r hx hy p) coins
#print axioms generated
#print axioms exact
end SatReview.Gen.Hist.VM.Tensor
