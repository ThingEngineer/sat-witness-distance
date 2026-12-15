import MatrixReader
namespace SatReview.Gen.Hist.VM.Matrix
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def stage := Flow.join reader MatchRow.allCode
def unit : Forge.Block := ⟨stage.code,_,accounts stage.clock⟩
def code := each 10 Matrix.unit
theorem stageOk (g : Bits) (i : Nat) (xs ys : Signals) (p : Nat × Bits) (s : Bits) (r : Bank)
    (a : Tile.signed xs) (b : Tile.signed ys) (u : i ≤ g.length) (v : p.snd.length = ys.length) :
    Executes stage (desk g i xs ys (cellBits xs.length p s) r)
      (desk (MatchRow.written xs ys p.fst p.snd i g) (part xs ys p i).next xs ys s r) :=
  Flow.link (readOk g i xs ys p s r)
    (MatchRow.full xs ys p.fst i p.snd g (outputBits xs []::s::r) a b u v)
theorem minimum (m : Nat) (rs : RowsB) : rs.length ≤ (stream m rs).length := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons p rs ih =>
    have t := divide (Direct.word m p.fst) (packetWord p.snd (stream m rs))
      (Nat.le_refl (cellBits m p (stream m rs)).length)
    exact Nat.succ_le_succ (Nat.le_trans ih (divide _ _ t.right).right)
theorem lower (xs ys : Signals) (rs : RowsB) (i : Nat) (g : Bits) :
    g.length ≤ (finish xs ys rs i g).length :=
  Nat.le_trans (Nat.le_add_right _ _) (Cross.rowTape _ _)
#print axioms stageOk
#print axioms minimum
#print axioms lower
end SatReview.Gen.Hist.VM.Matrix
