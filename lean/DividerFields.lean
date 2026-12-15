import DividerPrice
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def mass (a : Plan) (g : Bits) (r : Bank) := (VM.pack (arena (inletD a g r))).length

theorem supplied (a : Plan) (g : Bits) (r : Bank) :
    g.length ≤ mass a g r ∧ (Trial.pack a.x.reverse []).length ≤ mass a g r ∧
    widthD a ≤ mass a g r ∧ (Forge.binary a.b).length ≤ mass a g r := by
  let u := Trial.pack a.x.reverse []
  let m := markers a.n [false]
  let b := Forge.binary a.b
  let p := arena [g,valKey a.i,[],[],valKey (a.e+1),valKey (a.e+2),
    [],[],[],[],[],[],[],[],[],[],[]]
  let v := []::[]::r
  have h : (VM.pack (u::m::b::v)).length ≤ mass a g r := packedTail p _
  have k := Nat.le_trans (frameFits u (m::b::v)).right h
  have l := Nat.le_trans (frameFits m (b::v)).right k
  have len : m.length = widthD a := markersLen _ _
  have g0 : g.length ≤ mass a g r :=
    Nat.le_trans (frameFits g (valKey a.i::[]::[]::valKey (a.e+1)::valKey (a.e+2)::
      []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::u::m::b::v)).left
      (packedTail [[],[],[],[]] _)
  exact ⟨g0,Nat.le_trans (frameFits u _).left h,
    Nat.le_trans (Nat.le_of_eq len.symm) (Nat.le_trans (frameFits m _).left k),
    Nat.le_trans (frameFits b _).left l⟩
#print axioms supplied
end SatReview.Gen.Hist.VM.Divider
