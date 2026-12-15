import MatchRowWalk
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def flag := Forge.fork 5 (fun b => put 4 b)
def active := (First ;; flag) ;; each 6 body
def code := Forge.fork 6 (fun v => if v then active else put 4 true)
def start (g : Bits) (i : Nat) (w s : Bits) (r : Bank) :=
  g::Signal.digit i::[]::[]::[]::w::s::r
def finish (g : Bits) (i : Nat) (xs : Signals) (r : Bank) :=
  station (tape (indicatorLog xs i).gates g) (indicator xs i).next (indicator xs i).value [] [] r
theorem firstOk {d : Nat} (g : Bits) (i : Nat) (x : Aux) (b : Bool) (w s : Bits) (r : Bank)
    (p : (outKey x).length ≤ d) :
    Good d (First ;; flag) (MatchRow.start g i (b::w) (packetWord (outKey x) s) r)
      (station g i (bitAt x b) w s r) := by
  let z := [g,Signal.digit i,outKey x,[],[]]
  have h := chooseBit z w (s::r) b (fun t => put 4 t)
    (write d [g,Signal.digit i,outKey x,[]] [] (w::s::r) b)
  exact (FirstOk g (Signal.digit i) (b::w) (outKey x) s r p).next h
theorem restOk {d : Nat} (g : Bits) (i n : Nat) (x : Aux) (xs : Signals) (r : Bank)
    (a : Tile.signed xs) (b : Small xs d) (u : (outKey x).length ≤ d)
    (l : 2*(i+xs.length) ≤ d) (m : xs.length ≤ d) :
    Good d (each 6 body)
      (station g i x (bits n 1 xs.length) (outputBits xs []) r)
      (finish g i (x::signs xs n 1) r) := by
  let ys := x::signs xs n 1
  let k := indicator ys i
  let t := tape (indicatorLog ys i).gates g
  have z := walk xs n 1 i g r (Gen.done x) (unitLog x) a b u l
  exact Forge.Walk.exit [t,Signal.digit k.next,outKey k.value,[],[k.value.pos],[]] [] r z m
#print axioms firstOk
#print axioms restOk
end SatReview.Gen.Hist.VM.MatchRow
