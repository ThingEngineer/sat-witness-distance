import StampLoad
namespace SatReview.Gen.Hist.VM.Stamp
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def body (p : Bool) := Load ;; Stamp.choose p ;; wipe 2
def bank (g : Bits) (a : Aux) (w s : Bits) (r : Bank) := g::outKey a::[]::w::s::r
variable {d : Nat}
theorem one (a x : Aux) (b : Bool) (g w s : Bits) (r : Bank)
    (h : x.pos = true) (p : (outKey a).length ≤ d) (q : (outKey x).length ≤ d) :
    Forge.Walk d 4 (body a.pos) 1 (bank g a (b::w) (token (outKey x) s) r)
      (bank (tape (gates a x b) g) a w s r) := by
  apply once [g,outKey a,[],b::w] (packetWord (outKey x) s) r
  exact (LoadOk g (outKey a) (b::w) (outKey x) s r q).next
    ((selectOk a x b g w (s::r) h p q).next
    (clearAt [tape (gates a x b) g,outKey a] (outKey x) (w::s::r) q))
theorem whole (a : Aux) (w : Bits) (xs : Signals) (k i : Nat) (g s : Bits) (r : Bank)
    (h : Tile.signed xs) (p : (outKey a).length ≤ d) (q : Small xs d)
    (u : w.drop k = s) (v : s.length = xs.length) :
    Forge.Walk d 4 (body a.pos) xs.length (bank g a s (outputBits xs []) r)
      (bank (tape (seqRows a w xs k i) g) a [] [false] r) := by
  induction xs generalizing k g s with
  | nil => cases s with
    | nil => exact Forge.Walk.nil _ _ _ _
    | cons _ _ => cases v
  | cons x xs ih =>
    cases s with
    | nil => cases v
    | cons b s =>
      have t := splitWord w k b s u
      have z := Stamp.one a x b g s (outputBits xs []) r (h x (.head _)) p (q x (.head _))
      have y := ih (k+1) (tape (gates a x b) g) s (fun j hj => h j (.tail _ hj))
        (fun j hj => q j (.tail _ hj)) t.right (Nat.succ.inj v)
      have m := z.append y
      rw [Nat.add_comm 1] at m
      rw [Stamp.split,t.left,tapeJoin]
      exact m
#print axioms one
#print axioms whole
end SatReview.Gen.Hist.VM.Stamp
