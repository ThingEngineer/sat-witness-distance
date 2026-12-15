import ResolveTriple
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem scanOk {d n : Nat} {xs : Bus} (h : Room d n xs)
    (g i c : Bits) (z : Wire) (cl : Clause n) (s : Bits) (r : Bank)
    (b : short d z) (p : z.pos = true) (l : cl.length ≤ 3) :
    Good d scan (readIn g i c z xs (putList putLit cl s) r)
      (loaded g i c z xs s (first xs z cl) (second xs z cl) (third xs z cl) r) := by
  let u := putList putLit (cl.drop 1) s
  let v := putList putLit ((cl.drop 1).drop 1) s
  let x := first xs z cl
  let y := second xs z cl
  let t := third xs z cl
  let w := Splice.buf xs
  have e : wrap z = true::digitsOf z := by rw [wrap,p]
  have a := InitOk g i c (digitsOf z) w (putList putLit cl s) r (Nat.le_of_succ_le b)
  rw [← e] at a
  have sizes := shortAll h z cl b
  have f := nextOk h g i c z z cl s ([]::[]::r) b
  have k := FirstOk g i c (digitsOf z) w (wrap x) u r sizes.left
  have m := nextOk h g i c z x (cl.drop 1) s (wrap x::[]::r) sizes.left
  have j := SecondOk g i c (digitsOf z) w (wrap y) v (wrap x) r sizes.right.left
  have q := nextOk h g i c z y ((cl.drop 1).drop 1) s (wrap x::wrap y::r) sizes.right.left
  rw [three cl l] at q
  have last := dropBit d (buffer g i c (digitsOf z) w [] (wrap t)) s (wrap x::wrap y::r) false
  exact a.next (f.next (k.next (m.next (j.next (q.next last)))))
#print axioms scanOk
end SatReview.Gen.Hist.VM.Resolve
