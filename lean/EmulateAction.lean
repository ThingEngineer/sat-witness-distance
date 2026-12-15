import EmulateMotion
namespace SatReview.Gen.Hist.VM.Emulate
open Names Iso Aff Selector Schedule Query Forge TapeTM
def beginAt (p : Nat) (x : TapeTM.Cells) (u : Edit) : Nat :=
  match x with
  | [] => startAt p u
  | _::_ => p

def cells (F : Bits → Bits → Bank) (s : Tape) := F (bits s.here) (bits s.past)

theorem actionOk {P : Listing} {p i j t : Nat} {F : Bits → Bits → Bank}
    (h : PairAt i j F) (s : Tape) (u : Edit)
    (l : Placed P p (action p i j (TapeTM.scan s.here) t u)) :
    Route P ⟨Emulate.beginAt p s.here u,F (bits (rest s.here)) (bits s.past)⟩ 6
      ⟨t,cells F (edit s u)⟩ := by
  cases s with
  | mk y x =>
    cases u with
    | left =>
      have a := placedParts l
      have v := a.right
      dsimp only at v
      rw [Emulate.width] at v
      cases x with
      | nil => exact (backOk h [] y v).weaken (by decide : 4 ≤ 6)
      | cons c x =>
        exact (Emulate.put (h.left (bits y)) c x a.left).join (backOk h (c::x) y v)
    | stay v =>
      have b := Emulate.put (h.left (bits y)) v (rest x) (placedParts l).left
      cases x <;> exact b.weaken (by decide : 2 ≤ 6)
    | right v =>
      have b := Emulate.put (h.right (bits (rest x))) v y (placedParts l).left
      cases x <;> exact b.weaken (by decide : 2 ≤ 6)
#print axioms actionOk
end SatReview.Gen.Hist.VM.Emulate
