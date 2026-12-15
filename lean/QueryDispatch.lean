import QueryRequest
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- The caller supplies only the scheduler bank fields and binary history.
-- No CNF, query length, simulation fuel or expected answers are inputs.
def runPacked (q : Chance) (m : Program) (w : Bank) (coins : Bits) :=
  execute (compiledCompact q m) (rawTime (compactFee q m).clock (pack w).length)
    (enterCompact q m w) coins

def submit (q : Chance) (m : Program) (h : Head) (s code b : Bits) (r : Bank)
    (coins : Bits) : Option (Bool × Bits) :=
  match rowsFor q m h.y code with
  | none => none
  | some a => some (runPacked q m (initial h (allot (params q m) h.y) s a b r) coins)

theorem submitExact {n : Nat} (g : CNF (n+1)) (w : Width g) (q : Chance) (m : Program)
    (l : fitsAddress q g) (v : HistoryState) (sh : shrinking q (instanceAt q g) v)
    (u : threshold (instanceAt q g) ≤ v.snd)
    (x j z s b : Bits) (r : Bank) (e : b.length ≤ blockWidthFor q m (instanceAt q g))
    (coins : Bits) :
    let base := instanceAt q g
    let h : Head := ⟨x,putCNF g [],z,j⟩
    submit q m h s (historyBits v) b r coins =
      some (true, pack (dock h (blockWidthFor q m base) s (answer q m base v b r))) := by
  have t := (compactNative g q m v sh x j z s b r e coins).right
  dsimp only
  rw [submit]
  dsimp only
  rw [applyHistory g w q m l v u]
  dsimp only
  have eq : allot (params q m) (putCNF g []) = blockWidthFor q m (instanceAt q g) := allotExact g q m
  rw [eq,runPacked]
  apply congrArg some
  exact t
#print axioms submitExact
end SatReview.Gen.Hist.VM.Query
