import CrossMeter
namespace SatReview.Gen.Hist.VM.Cross
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem keepKeys {α : Type} {k i : Nat} {p : Build α k} (m : Meter p)
    (l : Logged p) {g : Bits} (h : i ≤ g.length) :
    (p i).next ≤ (tape (l i).gates g).length := by
  have u := m i
  rw [← (l i).agrees] at u
  exact Nat.le_trans u (Nat.le_trans (Nat.add_le_add_right h _) (rowTape _ _))

variable {a : Flow.Data} {g : Bits}
theorem writtenBound (h : Divider.Framed (plan a) g) : (divided a).next ≤ (written a g).length :=
  keepKeys (divideM _ _ _ _) (divideLog _ _ _ _) (i:=a.i) h.written

def found (a : Flow.Data) := Gen.lookup (consts a.e) a.j (divided a).value.snd a.m.kept (divided a).next
def after (a : Flow.Data) (g : Bits) :=
  tape (lookupLog (consts a.e) a.j (divided a).value.snd a.m.kept (divided a).next).gates (written a g)
theorem afterBound (h : Divider.Framed (plan a) g) : (found a).next ≤ (after a g).length :=
  keepKeys (lookupM _ _ _ _) (lookupLog _ _ _ _) (writtenBound h)
#print axioms keepKeys
#print axioms writtenBound
#print axioms afterBound
end SatReview.Gen.Hist.VM.Cross
