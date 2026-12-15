import HarvestClean
namespace SatReview.Gen.Hist.VM.Harvest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def spare (r : Bank) : Bank := []::[]::[]::[]::r
def retain (p k y : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::p::k::y::Harvest.spare r
def arranged (n w : Nat) (y : Bits) (v : HistoryState) (r : Bank) :=
  Harvest.buf (historyBits v) 0 (retain (Roster.ticks (2^w)) (Roster.ticks n) y r)
def output (u : Bits) (r : Bank) := u::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def finish := Flow.join Harvest.convert (Flow.join Load (Flow.join SearchRanks.machine Clean))
theorem finishOk (d : Input) (g : CNF d.n) (h : Legal d g) (l : d.limit < threshold d) (r : Bank) :
    Executes Harvest.finish (arranged d.n d.r (putCNF g []) (d.maps,d.limit) r)
      (Harvest.output (SearchRanks.word (extract d g)) r) := by
  let a := arranged d.n d.r (putCNF g []) (d.maps,d.limit) r
  let p := Roster.ticks (2^d.r)
  let k := Roster.ticks d.n
  let y := putCNF g []
  let z := putList putMap d.maps []
  have b := Character.marks (k:=2^d.r) (Flow.field (x:=a) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
  have t := Nat.le_trans (Nat.le_of_lt l) (Nat.add_le_add b b)
  have u := convertOk d.limit z (retain p k y r) t
  have j := LoadOk z (Roster.ticks d.limit) p k y r
  have v := SearchRanks.extracted d g h r
  exact Flow.link u (Flow.link j (Flow.link v (CleanOk p k y (Forge.binary d.limit) z _ r)))
#print axioms finishOk
end SatReview.Gen.Hist.VM.Harvest
