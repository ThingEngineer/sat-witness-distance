import StampMachine
namespace SatReview.Gen.Hist.VM.Stamp
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def dispatch := Forge.fork 6 phase
def machine : Piece := ⟨Stamp.dispatch.code,Forge.price Stamp.dispatch⟩
def input (a : Aux) (xs : Signals) (w g : Bits) (r : Bank) :=
  panel a xs w g ([a.pos]::r)
def output (a : Aux) (xs : Signals) (w g : Bits) (i : Nat) (r : Bank) :=
  panel a xs [] (doneBits xs a w i g) ([]::r)
theorem generated (a : Aux) (xs : Signals) (w g : Bits) (r : Bank) (i : Nat)
    (h : Tile.signed xs) (v : w.length = xs.length) :
    Executes machine (Stamp.input a xs w g r) (Stamp.output a xs w g i r) := by
  let x := Stamp.input a xs w g r
  have p : (outKey a).length ≤ Flow.mass x := Flow.field (x:=x) (.tail _ (.head _))
  have q : (outputBits xs []).length ≤ Flow.mass x := Flow.field (x:=x)
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have l := compiled a xs w g ([]::r) i h v p q
  apply Flow.charge (p:=Stamp.dispatch)
  exact chooseBit [g,outKey a,[],w,[],outputBits xs []] [] r a.pos phase l
theorem exact (a : Aux) (xs : Signals) (w g : Bits) (r : Bank) (i : Nat)
    (h : Tile.signed xs) (v : w.length = xs.length) (coins : Bits) :
    run (Flow.program machine) (VM.pack (arena (Stamp.input a xs w g r))) coins =
      (true,VM.pack (arena (Stamp.output a xs w g i r))) :=
  Flow.execute (generated a xs w g r i h v) coins
#print axioms generated
#print axioms exact
end SatReview.Gen.Hist.VM.Stamp
