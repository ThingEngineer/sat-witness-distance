import QueryScheduled
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem takeBound (z : Bits) (t : Nat) : (z.take t).length ≤ z.length := by
  induction t generalizing z with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    cases z with
    | nil => exact Nat.le_refl _
    | cons b z => exact Nat.succ_le_succ (ih z)

theorem insufficient {n : Nat} (g : CNF (n+1)) (w : Width g) (q : Chance) (m : Program)
    (l : fitsAddress q g) (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (u : threshold (instanceAt q g) ≤ v.snd)
    (x j z s : Bits) (r : Bank) (coins : Bits)
    (short : z.length < stageBits q (stageCap q (instanceAt q g)) m (atStage (instanceAt q g) v)) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let tail := historyBits v::r
    ∃ k, k ≤ (frontClock q m).bound (pack (initial h t s blank [] tail)).length ∧
      launch q m h s (historyBits v) r coins = some (k,true,
        pack (dock (replace h (z.drop t)) t s (output [true] [] tail))) := by
  let d := instanceAt q g
  let t := blockWidthFor q m d
  have a := launchExact g w q m l v sh u x j z s r coins
  have e := underflow q m d v (z.take t) (Nat.lt_of_le_of_lt (takeBound z t) short) (historyBits v::r)
  dsimp only at a
  rw [e] at a
  exact a
#print axioms takeBound
#print axioms insufficient
end SatReview.Gen.Hist.VM.Query
