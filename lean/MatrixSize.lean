import MatrixStage
namespace SatReview.Gen.Hist.VM.Matrix
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def bound (s : Nat) := s+2*s
def space (s : Nat) := (2*bound s+1)*15+s
structure Fits (xs ys : Signals) (rs : RowsB) (i : Nat) (g : Bits) (r : Bank) (s : Nat) : Prop where
  index : i ≤ g.length
  addr : (outputBits xs []).length ≤ s
  out : (outputBits ys []).length ≤ s
  rows : (stream xs.length rs).length ≤ s
  suffix : (VM.pack r).length ≤ s
  final : (finish xs ys rs i g).length ≤ s
variable {xs ys : Signals} {rs : RowsB} {i s : Nat} {g : Bits} {r : Bank} {p : Nat × Bits}
theorem paid (h : Matrix.Fits xs ys (p::rs) i g r s) :
    Flow.mass (desk g i xs ys (cellBits xs.length p (stream xs.length rs)) r) ≤ space s := by
  let t := cellBits xs.length p (stream xs.length rs)
  let cells := arena (panel g i xs ys ++ [t])
  have m : s ≤ bound s := Nat.le_add_right _ _
  have e := Nat.le_trans (Matrix.lower _ _ _ _ _) h.final
  have hg := Nat.le_trans e m
  have ha := Nat.le_trans h.addr m
  have hb := Nat.le_trans h.out m
  have ht : t.length ≤ bound s := Nat.le_trans (Nat.le_of_succ_le h.rows) m
  have hi : (Signal.digit i).length ≤ bound s :=
    Nat.le_trans (binSize _) (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans h.index e))
      (Nat.le_add_left _ _))
  have b : ∀ y, y ∈ cells → y.length ≤ bound s := by
    repeat (apply Series.cell; first | assumption | exact Nat.zero_le _)
    intro y hy
    cases hy
  exact Nat.le_trans (Series.rooms cells r b) (Nat.add_le_add_left h.suffix _)
theorem smaller (h : Matrix.Fits xs ys (p::rs) i g r s) :
    Matrix.Fits xs ys rs (part xs ys p i).next (MatchRow.written xs ys p.fst p.snd i g) r s := by
  have t : (cellBits xs.length p (stream xs.length rs)).length ≤ s :=
    Nat.le_of_succ_le h.rows
  have v := (divide _ _ (divide _ _ t).right).right
  have w := h.final
  rw [step] at w
  exact ⟨MatchRow.fresh _ _ _ _ _ _ h.index,h.addr,h.out,v,h.suffix,w⟩
#print axioms paid
#print axioms smaller
end SatReview.Gen.Hist.VM.Matrix
