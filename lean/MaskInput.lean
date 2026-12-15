import MaskPrice
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def initialBank (a : Data) (g : Bits) (i : Nat) (v : Bits) (r : Bank) :=
  arena (phase a g i 0 v ++ (markers a.r [false]::r))
def bytes (a : Data) (g : Bits) (i : Nat) (v : Bits) (r : Bank) :=
  (VM.pack (initialBank a g i v r)).length

theorem fieldsFit (a : Data) (g : Bits) (i : Nat) (v : Bits) (r : Bank) :
    let s := bytes a g i v r
    g.length ≤ s ∧ (Grove.stream a.xs []).length ≤ s ∧
      a.xs.length+1 ≤ s ∧ a.r+1 ≤ s ∧ (table a.ys).length ≤ s := by
  let x := Grove.stream a.xs []
  let w := markers a.xs.length [false]
  let m := markers a.r [false]
  let p : Bank := [evenKey i,[],[],[],[],[],[],[],[]]
  let u := table a.ys::m::r
  let z := w::m::u
  let t := [false]::[]::v::z
  have b : (VM.pack (x::t)).length ≤ bytes a g i v r := packedTail (arena (g::p)) _
  have f := Nat.le_trans (packedTail [[false],[],v] z) (Nat.le_trans (frameFits x t).right b)
  have l := Nat.le_trans (frameFits w (m::u)).right f
  have k := Nat.le_trans (frameFits m u).right l
  exact ⟨Nat.le_trans (frameFits g (p++(x::t))).left (packedTail [[],[],[],[]] _),
    Nat.le_trans (frameFits x t).left b,
    Nat.le_trans (Nat.le_of_eq (markersLen a.xs.length [false]).symm)
      (Nat.le_trans (frameFits w _).left f),
    Nat.le_trans (Nat.le_of_eq (markersLen a.r [false]).symm)
      (Nat.le_trans (frameFits m _).left l),
    Nat.le_trans (frameFits (table a.ys) _).left k⟩
#print axioms fieldsFit
end SatReview.Gen.Hist.VM.Mask
