import ForwardTags
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem selectOk {d : Nat} (a : Gate) (p : allowed a) (h : Emit.Fits (args a) d)
    (g s o : Bits) (r : Bank) :
    Good d Forward.select (work (args a) (gateBits a g) s o r)
      (work (args a) g (instruction a s) o r) := by
  have z := tagOk d (args a) g s o r false
  have b := tagOk d (args a) g s o r true
  have w := fun t => saveOk (args a) h g t o r
  cases a with
  | pin => cases p
  | logic => cases p
  | alloc x => exact zero _ (idle d (work (args (.alloc x)) g s o r))
  | raw x y c => exact one _ (one _ (zero _ (z.next (w _))))
  | bridge x y => exact one _ (one _ (one _ (zero _ (z.next ((tagOk d _ _ _ _ _ true).next (w _))))))
  | maj x y c i t =>
    let v := args (.maj x y c i t)
    have l := dropBit d [] (t::g) (Forward.tail v s o r) true
    have u := dropBit d [] g (Forward.tail v s o r) t
    exact one _ (one _ (one _ (one _
      (l.next (u.next (b.next ((tagOk d v g (true::s) o r true).next (w _))))))))
theorem stopOk {d : Nat} (x : Wire) (g s o : Bits) (r : Bank) (l : g.length ≤ d) :
    Good d Forward.select (work (args (.pin x)) (gateBits (.pin x) g) s o r)
      (work (args (.pin x)) [false] s o r) := by
  let v := args (.pin x)
  let t := Forward.tail v s o r
  have z : Good d stop (work v g s o r) (work v [false] s o r) :=
    (clearAt [] g t l).next (write d [] [] t false)
  exact one _ (zero _ z)
#print axioms selectOk
#print axioms stopOk
end SatReview.Gen.Hist.VM.Forward
