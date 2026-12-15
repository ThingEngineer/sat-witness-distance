import EmulateAction
namespace SatReview.Gen.Hist.VM.Emulate
open Names Iso Aff Selector Schedule Query Forge TapeTM
def inspect (p i j : Nat) (a : Nat → Nat) (e z o : Action) : Listing :=
  Emulate.read p i (startAt (p+2) e.fst) (p+2) (p+12) (p+22) ++
    (action (p+2) i j none (a e.snd) e.fst ++
      (action (p+12) i j (some false) (a z.snd) z.fst ++
        action (p+22) i j (some true) (a o.snd) o.fst))

theorem inspectSize (p i j : Nat) (a : Nat → Nat) (e z o : Action) :
    (inspect p i j a e z o).length = 32 := by
  rw [inspect,lenCat,lenCat,lenCat,actionSize,actionSize,actionSize]
  rfl

theorem inspectOk {P : Listing} {p i j : Nat} {F : Bits → Bits → Bank}
    (h : PairAt i j F) (s : Tape) (a : Nat → Nat) (e z o : Action)
    (l : Placed P p (inspect p i j a e z o)) :
    let u := TapeTM.select e z o (TapeTM.scan s.here)
    Route P ⟨p,cells F s⟩ 8 ⟨a u.snd,cells F (edit s u.fst)⟩ := by
  have f := placedParts l
  have g := placedParts f.right
  have w := g.right
  rw [actionSize] at w
  have v := placedParts w
  have t := v.right
  rw [actionSize] at t
  cases s with
  | mk y x =>
    have b := Emulate.get (h.left (bits y)) x f.left
    cases x with
    | nil => exact b.join (actionOk h ⟨y,[]⟩ e.fst g.left)
    | cons c x =>
      cases c with
      | none => exact b.join (actionOk h ⟨y,none::x⟩ e.fst g.left)
      | some c =>
        cases c with
        | false => exact b.join (actionOk h ⟨y,some false::x⟩ z.fst v.left)
        | true => exact b.join (actionOk h ⟨y,some true::x⟩ o.fst t)
#print axioms inspectSize
#print axioms inspectOk
end SatReview.Gen.Hist.VM.Emulate
