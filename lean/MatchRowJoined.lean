import MatchRowSpec
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def allCode := Flow.join machine (Flow.join Prepare (Flow.join Stamp.machine Release))
theorem full (xs ys : Signals) (n i : Nat) (w g : Bits) (r : Bank)
    (a : Tile.signed xs) (b : Tile.signed ys) (p : i ≤ g.length) (v : w.length = ys.length) :
    Executes allCode (source xs ys n i w g r) (result xs ys n i w g r) := by
  let z := signsFor xs n
  let h := indicator z i
  let t := tape (indicatorLog z i).gates g
  let k := Signal.digit h.next
  let o := outputBits ys []
  have m := generated xs n i g (w::o::r) a p
  have u := PrepareOk t k (outKey h.value) [h.value.pos] w o r
  have y := Stamp.generated h.value ys w t (k::[]::r) h.next b v
  have e := ReleaseOk (Stamp.doneBits ys h.value w h.next t) (outKey h.value) o k r
  have q : (row xs ys n w i).next = h.next := Stamp.sameNext h.value w ys h.next
  have f : written xs ys n w i g = Stamp.doneBits ys h.value w h.next t :=
    tapeJoin (indicatorLog z i).gates (writeLog ys h.value w h.next).gates g
  rw [result,q,f]
  exact Flow.link m (Flow.link u (Flow.link y e))
theorem exact (xs ys : Signals) (n i : Nat) (w g : Bits) (r : Bank)
    (a : Tile.signed xs) (b : Tile.signed ys) (p : i ≤ g.length) (v : w.length = ys.length)
    (coins : Bits) :
    run (Flow.program allCode) (VM.pack (arena (source xs ys n i w g r))) coins =
      (true,VM.pack (arena (result xs ys n i w g r))) :=
  Flow.execute (full xs ys n i w g r a b p v) coins
#print axioms full
#print axioms exact
end SatReview.Gen.Hist.VM.MatchRow
