import YieldWordOpen
namespace SatReview.Gen.Hist.VM.YieldWord
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem crop (w x : Bits) (r : Bank) :
    Runs clipCode (w::x::[]::[]::r) (clipTime x.length w.length)
      (w.take (leading x)::x::[]::[]::r) := by
  let y := rev (w.take (leading x)) []
  have a := clipScan w x [] [] r
  have b := pull3 (show At clipCode 6 (.take 3 8 7 7) from rfl) (w.drop (leading x)) x y [] r
  have c := clipDiscard (w.drop (leading x)) x y r
  have d := clipReverse [] x (rev (w.take (leading x)) []) r
  rw [undo,revLen,List.length_nil,Nat.add_zero] at d
  have l := leadingLe x
  exact (((a.join b).join c).join d).weaken
    (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 6 l) 2) 1)
      (Nat.add_le_add_right (dropAtMost w _) 1))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_trans (takeAtMost w _) l)) 1))

def cost : Budget (fun u => clipTime u u) :=
  together (together ((lin 6 2).add (Budget.fixed 1)) (Budget.size.add (Budget.fixed 1))) (lin 2 1)
def clip : Piece := ⟨rebase 5 clipCode,cost.clock⟩
theorem clipOk (w x : Bits) (r : Bank) :
    Executes clip ([]::w::x::[]::[]::r) ([]::w.take (leading x)::x::[]::[]::r) := by
  let b := []::w::x::[]::[]::r
  have u : x.length ≤ Flow.mass b := Flow.field (x:=b) (.tail _ (.tail _ (.head _)))
  have v : w.length ≤ Flow.mass b := Flow.field (x:=b) (.tail _ (.head _))
  exact (runSafe [[],[],[],[],[]] (crop w x r)).grow (Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 6 u) 2) 1)
      (Nat.succ_le_succ v)) (Nat.succ_le_succ (Nat.mul_le_mul_left 2 u))) (cost.covers _))
#print axioms crop
#print axioms clipOk
end SatReview.Gen.Hist.VM.YieldWord
