import ForgeBasicMeter
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem plusM (p : Constants) (w : Nat) (x y : Bus) (s : Bool) :
    Meter (plus p w x y s) := by
  unfold plus
  apply seqM
  · apply stepM
    exact fun _ _ i => Nat.add_le_add_left (show 5 ≤ 25 by decide) i
  · exact fun _ => unitM _

theorem chooseM (p : Constants) (w : Nat) (c : Wire) (x y : Bus) :
    Meter (Gen.choose p w c x y) := by
  unfold Gen.choose
  apply seqM
  · apply stepM
    exact fun _ _ i => Nat.add_le_add_left (show 3 ≤ 15 by decide) i
  · exact fun _ => unitM _

theorem divideM (p : Constants) (w b : Nat) (x : Bus) : Meter (divide p w b x) := by
  unfold divide
  apply stepM
  intro j qr
  unfold divStep
  apply resetM
  exact seqM (plusM _ _ _ _ _) (fun _ => seqM (chooseM _ _ _ _ _) (fun _ => unitM _))

theorem tailM (p : Constants) (w a b : Nat) (x y : Bus) : Meter (tailSelect p w a b x y) := by
  unfold tailSelect
  apply resetM
  exact seqM (plusM _ _ _ _ _) (fun _ => seqM (plusM _ _ _ _ _) (fun _ => chooseM _ _ _ _ _))

theorem checkM (p : Constants) (x : Bus) (f : Source) : Meter (checkSource p x f) := by
  unfold checkSource
  apply stepM
  exact fun _ _ i => Nat.add_le_add_left (show 3 ≤ 15 by decide) i
#print axioms plusM
#print axioms chooseM
#print axioms divideM
#print axioms tailM
#print axioms checkM
end SatReview.Gen.Hist.VM.Forge
