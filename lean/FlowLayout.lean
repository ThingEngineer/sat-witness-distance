import FlowlayoutB
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def layout := join layoutA layoutB
def target (g : Bits) (i j : Nat) (ys : List Nat) (addr : Bus)
    (z o t u q m x : Bits) (r : Bank) :=
  Socket.beforeLookup g i j ys addr (z::o::t::u::q::m::x::r)
theorem layoutOk (g : Bits) (i j : Nat) (ys : List Nat) (addr : Bus)
    (z o t u q m x : Bits) (r : Bank) (h : 0 < i) :
    Executes layout
      (spun g (valKey i) z o (Trial.pack addr []) q m (t::u::Mask.table ys::Roster.ticks j::x::r))
      (target g i j ys addr z o t u q m x r) := by
  have a := layoutAOk g (Forge.binary i) z o (Trial.pack addr []) q m t u (Mask.table ys)
    (Roster.ticks j) x r
  have b := layoutBOk g (Grove.evenKey i) q m (Trial.pack addr []) (Mask.table ys) z o t u
    (Roster.ticks j) x r
  rw [Grove.evenForm h] at b
  rw [Grove.oddForm h,target,Socket.beforeLookup,Canopy.entry,Grove.station,Grove.evenForm h]
  exact link a b
#print axioms layoutOk
end SatReview.Gen.Hist.VM.Flow
