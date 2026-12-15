import TwinAxisEnd
namespace SatReview.Gen.Hist.VM.TwinAxis
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def machine (c : Clock) := Flow.join TwinAxis.prepare (Flow.join (Cascade.machine c)
  (Flow.join Second (Flow.join (Cascade.machine c) (Flow.join Pair post))))
variable (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) (r : Bank)
theorem paid (z : Bits) (h : Bits) (ys : Signals) (j : Nat) :
    (VM.pack r).length ≤ Flow.mass (Cascade.initial b ys j n g (z::h::r)) :=
  packedTail (arena (Cascade.initial b ys j n g [z,h])) r
theorem generated (c : Clock) (p : i ≤ g.length) (l : xs.length = TwinAxis.width b n + TwinAxis.width b n)
    (w : Columns.rectangular b) (a : Tile.signed xs)
    (t : (printed b xs i n g).length ≤ c.bound (VM.pack r).length) :
    Executes (machine c) (TwinAxis.start b xs i n g r) (result b xs i n g r) := by
  let k := TwinAxis.width b n
  let x := left b xs i n
  let y := right b xs i n
  have z := split xs l
  have j : b.width*(n+1) ≤ (xs.take k).length :=
    Nat.le_of_eq ((size b n).symm.trans z.left.symm)
  have h : b.width*(n+1) ≤ (xs.drop k).length :=
    Nat.le_of_eq ((size b n).symm.trans z.right.symm)
  have u := Cascade.fresh b (xs.take k) i n g p
  have v : (both b xs i n g).length ≤ c.bound (VM.pack r).length :=
    Nat.le_trans (Cascade.earlier (Tile.grid x.value y.value y.next) _) t
  have m : (edge b xs i n g).length ≤ c.bound (VM.pack r).length :=
    Nat.le_trans (Cascade.earlier (Cascade.records b (xs.drop k) x.next n) _) v
  have f := Duplex.signs xs k a
  have z1 := paid b n g r (outputBits (xs.drop k) []) (Roster.ticks n) (xs.take k) i
  have z2 := paid b n (edge b xs i n g) r (outputBits x.value []) [] (xs.drop k) x.next
  have ax := Cascade.exact c p j w f.left (Nat.le_trans m (monotoneClock c z1))
  have ay := Cascade.exact c u h w f.right (Nat.le_trans v (monotoneClock c z2))
  exact Flow.link (prepareOk b xs i n g r l) (Flow.link ax (Flow.link (secondOk b xs i n g r)
    (Flow.link ay (Flow.link (pairOk b xs i n g r) (postOk b xs i n g r p l)))))
#print axioms paid
#print axioms generated
end SatReview.Gen.Hist.VM.TwinAxis
