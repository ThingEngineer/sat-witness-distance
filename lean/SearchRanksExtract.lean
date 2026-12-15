import SearchRanksLoop
namespace SatReview.Gen.Hist.VM.SearchRanks
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def word {n : Nat} : Option (Word n) → Bits
  | none => []
  | some a => packetWord (serialize n (SatReview.extend n a)) []
def finished {n : Nat} (g : CNF n) (w : Nat) (ms : List MapData) (k : Nat)
    (u : Option (Word n)) (r : Bank) :=
  LoadInput (Roster.ticks (2^w)) (Roster.ticks n) (putCNF g []) (Forge.binary k)
    (putList putMap ms []) (word u) ([]::r)
theorem exact (d : Input) {n : Nat} (g : CNF n) :
    answer g d.r d.maps d.limit = word (extract d g) := by
  rw [answer,extract]
  cases Hist.scan g d.r d.maps d.limit with
  | none => rfl
  | some j =>
    let i := rebuild d.r d.maps j
    have w : Direct.word n i = serialize n (SatReview.extend n (restrict n (asBit i))) := by
      apply Direct.serialEq
      intro s l
      unfold SatReview.extend
      rw [dif_pos l]
      rfl
    exact congrArg (fun b => packetWord b []) w
theorem extracted (d : Input) (g : CNF d.n) (h : Legal d g) (r : Bank) :
    Executes machine (SearchRanks.input g d.r d.maps d.limit r)
      (SearchRanks.finished g d.r d.maps d.limit (extract d g) r) := by
  have p := runSearch g h.width h.maps r
  rw [SearchRanks.output,desk,exact d g] at p
  exact p
#print axioms exact
#print axioms extracted
end SatReview.Gen.Hist.VM.SearchRanks
