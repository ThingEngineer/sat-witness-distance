import ColumnsShift
namespace SatReview.Gen.Hist.VM.Columns
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def first (b : Gen.Block) := b.rows.getD 0 []
def out (b : Gen.Block) (i : Nat) := reserve (first b) i
def tail (xs : Signals) (b : Gen.Block) (r : Bank) :=
  outputBits xs []::Matrix.stream xs.length b.rows.enum::r
def source (xs : Signals) (b : Gen.Block) (i : Nat) (g : Bits) (r : Bank) :=
  Columns.input (first b) i g ([]::[]::[]::[]::Columns.tail xs b r)
def result (xs : Signals) (b : Gen.Block) (i : Nat) (g : Bits) (r : Bank) :=
  let t := fixedTable xs b i
  Matrix.desk (tape (fixedLog xs b i).gates g) t.next xs t.value [] r
def machine := Flow.join device (Flow.join Shift Matrix.machine)
def rectangular (b : Gen.Block) := ∀ p, p ∈ b.rows.enum → p.snd.length = (first b).length
theorem identical (xs : Signals) (b : Gen.Block) (i : Nat) (g : Bits) (r : Bank) :
    result xs b i g r =
      Matrix.finalPanel xs (out b i).value b.rows.enum (out b i).next (made (first b) i g) ++ ([]::r) := by
  have t : (fixedLog xs b i).gates =
      (Columns.log (first b) i).gates ++ ((Matrix.logs xs (out b i).value b.rows.enum
        (out b i).next).gates ++ []) := rfl
  rw [result,t,Tile.emptyRight,tapeJoin]
  rfl
theorem full (xs : Signals) (b : Gen.Block) (i : Nat) (g : Bits) (r : Bank)
    (a : Tile.signed xs) (p : i ≤ g.length) (v : rectangular b) :
    Executes machine (source xs b i g r) (result xs b i g r) := by
  let t := out b i
  let u := Columns.tail xs b r
  let z := made (first b) i g
  have w := generated (first b) i g ([]::[]::[]::[]::u) p
  have k := ShiftOk z (Signal.digit t.next) (outputBits t.value []) u
  have h : Matrix.valid t.value b.rows.enum :=
    fun y hy => (v y hy).trans (count (first b) i).right.symm
  have l := Matrix.generated a (positive (first b) i) h (fresh (first b) i g p) r
  rw [identical]
  exact Flow.link w (Flow.link k l)
#print axioms identical
#print axioms full
end SatReview.Gen.Hist.VM.Columns
