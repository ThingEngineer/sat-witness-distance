import MatchRowCode
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def capacity (s : Nat) := s+2*(s+s)
def budget : Budget capacity :=
  together Budget.size ((Budget.fixed 2).mul (together Budget.size Budget.size))
def machine : Piece := ⟨MatchRow.code.code,(applyBudget (Forge.price MatchRow.code) budget).clock⟩
def input (xs : Signals) (n i : Nat) (g : Bits) (r : Bank) :=
  MatchRow.start g i (Direct.word xs.length n) (outputBits xs []) r
theorem generated (xs : Signals) (n i : Nat) (g : Bits) (r : Bank)
    (a : Tile.signed xs) (p : i ≤ g.length) :
    Executes machine (MatchRow.input xs n i g r) (finish g i (signsFor xs n) r) := by
  let x := MatchRow.input xs n i g r
  let s := Flow.mass x
  have b : (outputBits xs []).length ≤ s := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have z := outputBounds xs []
  have h : i ≤ s := Nat.le_trans p (Flow.field (x:=x) (.head _))
  have k := Nat.le_trans z.left b
  have u : s ≤ capacity s := Nat.le_add_right _ _
  have v : 2*(i+xs.length) ≤ capacity s :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add h k)) (Nat.le_add_left _ _)
  have t := correct xs n i g r a
    (fun y hy => Nat.le_trans (z.right.right y hy) (Nat.le_trans b u)) v (Nat.le_trans k u)
  exact t.sound.grow (Nat.le_trans (MatchRow.code.paid.covers (capacity s))
    ((applyBudget (Forge.price MatchRow.code) budget).covers s))
#print axioms generated
end SatReview.Gen.Hist.VM.MatchRow
