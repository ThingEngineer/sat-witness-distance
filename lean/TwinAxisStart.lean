import TwinAxisSpec
namespace SatReview.Gen.Hist.VM.TwinAxis
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def trail (b : Gen.Block) (n : Nat) (r : Bank) :=
  Duplex.enc b::Duplex.dim b::Duplex.ticks b::Roster.ticks n::[]::[]::[]::[]::[]::[]::[]::[]::r
def start (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) (r : Bank) :=
  Addressing.initial g (Signal.digit i) xs (TwinAxis.width b n) 1 (trail b n r)
def firstTail (b : Gen.Block) (xs : Signals) (n : Nat) (r : Bank) :=
  outputBits (xs.drop (TwinAxis.width b n)) []::Roster.ticks n::r
def secondTail (b : Gen.Block) (xs : Signals) (i n : Nat) (r : Bank) :=
  outputBits (left b xs i n).value []::[]::r
def prepare := Flow.join Addressing.takeOne First
variable (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) (r : Bank)
theorem prepareOk (l : xs.length = TwinAxis.width b n + TwinAxis.width b n) :
    Executes TwinAxis.prepare (TwinAxis.start b xs i n g r)
      (Cascade.initial b (xs.take (TwinAxis.width b n)) i n g (firstTail b xs n r)) :=
  Flow.link (Addressing.groupOk g (Signal.digit i) xs (TwinAxis.width b n) 1
    (trail b n r) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq l.symm)))
    (FirstOk _ _ _ _ _ _ _ _ _ _ r)
theorem secondOk :
    Executes Second (Cascade.output b (xs.take (TwinAxis.width b n)) i n g (firstTail b xs n r))
      (Cascade.initial b (xs.drop (TwinAxis.width b n)) (left b xs i n).next n (edge b xs i n g)
        (secondTail b xs i n r)) :=
  SecondOk _ _ _ _ _ _ _ _ _ _ r
def spare (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem pairOk :
    let y := right b xs i n
    Executes Pair (Cascade.output b (xs.drop (TwinAxis.width b n)) (left b xs i n).next n
      (edge b xs i n g) (secondTail b xs i n r))
      (Tile.entry (left b xs i n).value y.value y.next (both b xs i n g) [false] (spare r)) :=
  PairOk _ _ _ _ _ _ _ _ _ r
#print axioms prepareOk
#print axioms secondOk
#print axioms pairOk
end SatReview.Gen.Hist.VM.TwinAxis
