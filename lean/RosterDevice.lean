import RosterPrice
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def initial {n : Nat} (f : CNF n) (L : Nat) (g : Bits) (i : Nat)
    (ys : List Nat) (r : Bank) :=
  arena (Canopy.entry g i (height f L) (blank (Mask.table ys::putCNF f []::r)))
def volume {n : Nat} (f : CNF n) (L : Nat) (g : Bits) (i : Nat)
    (ys : List Nat) (r : Bank) := (VM.pack (initial f L g i ys r)).length

theorem sizeInfo {n : Nat} (f : CNF n) (L : Nat) (g : Bits) (i : Nat)
    (ys : List Nat) (r : Bank) :
    let s := volume f L g i ys r
    g.length ≤ s ∧ (Mask.table ys).length ≤ s ∧ (putCNF f []).length ≤ s := by
  let t := putCNF f []::r
  let u := Mask.table ys::t
  let p := evenKey i::[]::[]::[]::[]::[]::[]::[]::ticks (height f L)::[]::blank []
  have a : (VM.pack u).length ≤ volume f L g i ys r := packedTail (arena (g::p)) _
  exact ⟨Nat.le_trans (frameFits g (p++u)).left (packedTail [[],[],[],[]] _),
    Nat.le_trans (frameFits _ t).left a,
    Nat.le_trans (frameFits (putCNF f []) r).left (Nat.le_trans (frameFits _ t).right a)⟩

theorem deviceExact {n i : Nat} (f : CNF n) (L : Nat) (g : Bits) (h : i ≤ g.length)
    (ys : List Nat) (l : ys.length ≤ 2^height f L) (r : Bank) (coins : Bits) :
    run (device L) (VM.pack (initial f L g i ys r)) coins =
      (true,VM.pack (arena (exitState g i (height f L) ys (putCNF f []::r)))) := by
  let s := volume f L g i ys r
  have a := sizeInfo f L g i ys r
  have b := room (heightCap f L a.right.right) (Nat.le_trans h a.left)
    a.right.left l (Nat.le_refl _)
  have p := assemble b g (putCNF f []::r)
  exact timedDeviceRun p.sound (priceFor L).clock
    (Nat.le_trans (selectCode.paid.covers (limit s (Canopy.period L s))) ((priceFor L).covers s)) coins
#print axioms sizeInfo
#print axioms deviceExact
end SatReview.Gen.Hist.VM.Roster
