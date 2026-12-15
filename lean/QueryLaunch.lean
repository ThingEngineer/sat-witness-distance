import QueryStandard
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Only scheduler fields, the current history and the unconsumed tape are supplied.
-- The history survives the call in the first untouched register.
def launch (q : Chance) (m : Program) (h : Head) (s code : Bits) (r : Bank) (coins : Bits) :=
  match rowsFor q m h.y code with
  | none => none
  | some a =>
    let t := allot (params q m) h.y
    let w := pack (initial h t s a [] (code::r))
    some (fuel (oneDevice q m) w,run (oneDevice q m) w coins)

theorem launchExact {n : Nat} (g : CNF (n+1)) (w : Width g) (q : Chance) (m : Program)
    (l : fitsAddress q g) (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (u : threshold (instanceAt q g) ≤ v.snd)
    (x j z s : Bits) (r : Bank) (coins : Bits) :
    let d := instanceAt q g
    let t := blockWidthFor q m d
    let h : Head := ⟨x,putCNF g [],z,j⟩
    let tail := historyBits v::r
    ∃ k, k ≤ (frontClock q m).bound (pack (initial h t s blank [] tail)).length ∧
      launch q m h s (historyBits v) r coins = some (k,true,
        pack (dock (replace h (z.drop t)) t s (answer q m d v (z.take t) tail))) := by
  have a := standard g q m v sh x j z s (historyBits v::r) coins
  dsimp only at a ⊢
  refine ⟨_,a.left,?_⟩
  rw [launch,applyHistory g w q m l v u]
  dsimp only
  have e : allot (params q m) (putCNF g []) = blockWidthFor q m (instanceAt q g) := allotExact g q m
  rw [e,a.right]
#print axioms launchExact
end SatReview.Gen.Hist.VM.Query
