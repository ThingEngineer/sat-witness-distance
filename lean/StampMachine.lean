import StampRun
namespace SatReview.Gen.Hist.VM.Stamp
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def issue (v : Bool) := each 4 (body v)
def panel (a : Aux) (xs : Signals) (w g : Bits) (r : Bank) :=
  g::outKey a::[]::w::[]::outputBits xs []::r
def phase (p : Bool) := Start.twin 5 4 ;; Stamp.issue p
def device (p : Bool) : Piece := ⟨(phase p).code,Forge.price (phase p)⟩
def doneBits (xs : Signals) (a : Aux) (w : Bits) (i : Nat) (g : Bits) :=
  tape (writeLog xs a w i).gates g
theorem compiled {d : Nat} (a : Aux) (xs : Signals) (w g : Bits) (r : Bank) (i : Nat)
    (h : Tile.signed xs) (v : w.length = xs.length)
    (p : (outKey a).length ≤ d) (q : (outputBits xs []).length ≤ d) :
    Good d (phase a.pos) (panel a xs w g r) (panel a xs [] (doneBits xs a w i g) r) := by
  let y := outputBits xs []
  have t := outputBounds xs []
  have z := whole a w xs 0 i g w (y::r) h p
    (fun x hx => Nat.le_trans (t.right.right x hx) q) rfl v
  have l := Forge.Walk.exit [tape (seqRows a w xs 0 i) g,outKey a,[],[]] [] (y::r)
    z (Nat.le_trans t.left q)
  have k := twinOk (i:=4) (j:=3) (F:=fun U V => outKey a::[]::w::V::U::r)
    ⟨fun V => ⟨[outKey a,[],w,V],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[outKey a,[],w],U::r,rfl,fun _ => rfl⟩⟩ y g q
  rw [doneBits,actual]
  exact k.next l
#print axioms compiled
end SatReview.Gen.Hist.VM.Stamp
