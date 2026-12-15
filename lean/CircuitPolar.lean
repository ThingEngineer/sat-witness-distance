import CircuitSelect
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def act (es : Entries) (a : Args) (b : Bits) (m : Mode) :=
  effect (digitsOf a.c) (digitsOf a.z) es b (Circuit.read es a.a) (Circuit.read es a.b)
    (Circuit.read es a.c) a.c.pos m
theorem selectOk {d : Nat} (es : Entries) (a : Args) (g b : Bits) (m : Mode) (r : Bank)
    (h : Emit.Fits a d) :
    Good d (Circuit.select ;; Circuit.clear) (Circuit.loaded es a (tag m g) b r)
      (desk (act es a b m).fst g (act es a b m).snd r) := by
  let k := digitsOf a.c
  let j := digitsOf a.z
  let x := Circuit.value es a.a
  let y := Circuit.value es a.b
  let z := Circuit.value es a.c
  let t := tag m g
  let w := polar a t
  let l := [[],k,j,[],[],[],Ledger.tape es]
  let v := b::[]::[]::[]::r
  apply Good.next _ (clearOk k j _ _ _ r h.c h.z)
  apply chooseBit [[],k,j,[],[],[],Ledger.tape es,w,b] [] ([y]::[z]::r) x
    (fun u => Forge.fork 10 (fun f => Forge.fork 11 (polarize u f)))
  apply chooseBit [[],k,j,[],[],[],Ledger.tape es,w,b,[]] [] ([z]::r) y
    (fun f => Forge.fork 11 (polarize x f))
  apply chooseBit [[],k,j,[],[],[],Ledger.tape es,w,b,[],[]] [] r z (polarize x y)
  let f := fun p q s : Bool => eat 7 ;; Circuit.dispatch (x == p) (y == q) (z == s) s
  apply chooseBit l (a.b.pos::a.c.pos::a.z.pos::t) v a.a.pos
    (fun p => Forge.fork 7 (fun q => Forge.fork 7 (f p q)))
  apply chooseBit l (a.c.pos::a.z.pos::t) v a.b.pos (fun q => Forge.fork 7 (f a.a.pos q))
  apply chooseBit l (a.z.pos::t) v a.c.pos (f a.a.pos a.b.pos)
  exact (dropBit d l t v a.z.pos).next
    (Circuit.dispatchOk k j es g b (x == a.a.pos) (y == a.b.pos) (z == a.c.pos) a.c.pos m r h.c h.z)
#print axioms selectOk
end SatReview.Gen.Hist.VM.Circuit
