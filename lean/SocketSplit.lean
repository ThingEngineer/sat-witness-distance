import SocketDispatch
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
theorem outs {d : Nat} (xs : Signals) (l : small d xs)
    (g i a b m t s u c h v y w : Bits) (r : Bank) :
    Forge.Walk d 11 pullOut xs.length
      (rack g i a b m t (markers xs.length s) (Grove.stream xs u) c h v y w ++ r)
      (rack g i a (Grove.stream xs.reverse b) (markers xs.length m) t s u c h v y w ++ r) := by
  induction xs generalizing b m with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have p := pullOutOk x g i a b m t (markers xs.length s) (Grove.stream xs u)
      c h v y w r l.left
    have q := p.append (ih l.right (signal x b) (true::m))
    rw [Nat.add_comm 1,markersSucc] at q
    rw [revSignal,Grove.streamJoin]
    exact q

theorem ins {d : Nat} (xs : Signals) (l : small d xs)
    (g i a b m t s u c h v y w : Bits) (r : Bank) :
    Forge.Walk d 15 pullIn xs.length
      (rack g i a b m t s (Grove.stream xs u) c (markers xs.length h) v y w ++ r)
      (rack g i (Grove.stream xs.reverse a) b m t s u c h v y w ++ r) := by
  induction xs generalizing a with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    have p := pullInOk x g i a b m t s (Grove.stream xs u) c (markers xs.length h)
      v y w r l.left
    have q := p.append (ih l.right (signal x a))
    rw [Nat.add_comm 1] at q
    rw [revSignal,Grove.streamJoin]
    exact q
#print axioms outs
#print axioms ins
end SatReview.Gen.Hist.VM.Socket
