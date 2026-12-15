import StartPins
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def startCode := allocateCode ;; preset ;; comparison

def finished (e v : Nat) (g s u : Bits) (r : Bank) :=
  retained e (tape (initialPart e v) g)
    (unary (e+1) s::putNumber v u::[]::ownerBits (rankBus e).reverse::r)

theorem startOk {d e v : Nat} (h : ceiling e ≤ d) (l : (Forge.binary v).length ≤ d)
    (g s u : Bits) (r : Bank) :
    Good d startCode (beginAt g (unary (e+1) s) (putNumber v u) r)
      (finished e v g s u r) := by
  have a := allocateOk h l g s u r
  have b := presetOk h g s (putNumber v u) v r
  have c := comparisonOk h l (tape (labels e ++ pinsAt e) g) s (putNumber v u) (backwards e::r)
  rw [finished,initialPart,tapeJoin,tapeJoin,← keptRank]
  exact a.next (b.next c)

def sourceData {n : Nat} (g : CNF n) := putList (putList putLit) g []
def historyData (v : HistoryState) := putList putMap v.fst []

def incoming {e : Nat} (g : CNF (e+1)) (v : HistoryState) (t : Bits) (r : Bank) :=
  arena (beginAt t (putCNF g []) (historyBits v) r)

def outgoing {e : Nat} (g : CNF (e+1)) (v : HistoryState) (t : Bits) (r : Bank) :=
  arena (finished e v.snd t (sourceData g) (historyData v) r)

theorem exactStart {d e : Nat} (g : CNF (e+1)) (v : HistoryState)
    (h : ceiling e ≤ d) (l : (Forge.binary v.snd).length ≤ d) (t : Bits) (r : Bank) :
    Runs startCode.code (incoming g v t r) (startCode.bill d) (outgoing g v t r) :=
  (startOk h l t (sourceData g) (historyData v) r).sound
#print axioms startOk
#print axioms exactStart
end SatReview.Gen.Hist.VM.Start
