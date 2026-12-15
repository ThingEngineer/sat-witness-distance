import RosterTransition
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def exitState (g : Bits) (i j : Nat) (ys : List Nat) (r : Bank) :=
  let z := selection j ys i
  let out := Grove.stream z.value.snd.reverse (Grove.stream z.value.fst.reverse [])
  let u := tape (selectionLog j ys i).gates g
  Mask.phase (Mask.values j i ys) u z.next j out ++ ([]::Mask.table ys::r)

theorem logTape (i j : Nat) (ys : List Nat) (g : Bits) :
    tape (selectionLog j ys i).gates g =
    tape (records (Mask.values j i ys) (List.range j) (secondKey j i)).gates (secondTape j i g) := by
  have t := Mask.agree j i ys
  dsimp only at t
  rw [t,Start.nilEnd,tapeJoin,tapeJoin]
  rfl

theorem assemble {d j i : Nat} {ys : List Nat} (h : FitsAll i j d ys) (g : Bits) (r : Bank) :
    Good d selectCode (Canopy.entry g i j (blank (Mask.table ys::r)))
      (exitState g i j ys r) := by
  rw [exitState,logTape]
  exact selectionOk h g r
#print axioms logTape
#print axioms assemble
end SatReview.Gen.Hist.VM.Roster
