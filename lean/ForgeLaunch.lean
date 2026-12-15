import ForgeRequest
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def fromRecords (q : Chance) (m : Program) (h : Head) (s code : Bits) (r : Bank) (coins : Bits) :=
  match request q m h.y code with
  | none => none
  | some d =>
    let t := allot (params q m) h.y
    let w := pack (incoming h t s d (code::r))
    some (fuel (onlineDevice q m) w,run (onlineDevice q m) w coins)

theorem launchRecords {n : Nat} (g : CNF (n+1)) (w : Width g) (q : Chance) (m : Program)
    (l : fitsAddress q g) (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (u : threshold (instanceAt q g) ≤ v.snd)
    (x j z s : Bits) (r : Bank) (coins : Bits) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let tail := historyBits v::r
    ∃ k, k ≤ (integratedClock q m).bound (pack (Query.initial h t s blank [] tail)).length ∧
      fromRecords q m h s (historyBits v) r coins = some (k,true,
        pack (dock (replace h (z.drop t)) t s (Query.answer q m d v (z.take t) (spare tail)))) := by
  have a := onlineCost g q m v sh x j z s (historyBits v::r)
  have b := onlineExact g q m v sh x j z s (historyBits v::r) coins
  dsimp only at a b ⊢
  refine ⟨_,a,?_⟩
  rw [fromRecords,activeRequest g w q m l v u]
  dsimp only
  have e : allot (params q m) (putCNF g []) = blockWidthFor q m (instanceAt q g) := allotExact g q m
  rw [e,b]
#print axioms launchRecords
end SatReview.Gen.Hist.VM.Forge
