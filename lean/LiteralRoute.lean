import LiteralSyntax
namespace SatReview.Gen.Hist.VM
open Names
def scanState (p : Nat) (w x y : Bits) (v : Bool) (c : Bits) : Config :=
  ⟨p,[w,x,y,flag v,c]⟩

theorem setFlag (w x y : Bits) (v : Bool) (c : Bits) :
    Route satCode (scanState 37 w x y v c) 2 (scanState 39 w x y true c) := by
  have l := take3 pc37 w x y (flag v) c
  cases v <;> exact l.join (put3 pc38 w x y [] c)

theorem readSign (a b : Bool) (w x y : Bits) (v : Bool) (c : Bits) :
    Route satCode (scanState 28 (a::w) (false::b::x) y v c) 6
      (scanState 39 (a::w) x y (v || (a == b)) c) := by
  let t := b::x
  let r := [y,flag v,c]
  have u := take1 pc28 (a::w) (false::t) r
  have l := take0 pc29 (a::w) (t::r)
  have z := ((u.join l))
  cases a with
  | false =>
    have m := (z.join (put0 pc30 w (t::r))).join (take1 pc32 (false::w) t r)
    cases b with
    | false => cases v <;> exact m.join (setFlag _ _ _ _ _)
    | true => cases v <;> exact m.weaken (by decide)
  | true =>
    have m := (z.join (put0 pc31 w (t::r))).join (take1 pc33 (true::w) t r)
    cases b with
    | false => cases v <;> exact m.weaken (by decide)
    | true => cases v <;> exact m.join (setFlag _ _ _ _ _)

theorem shiftIndex (a : Bool) (w x y : Bits) (v : Bool) (c : Bits) :
    Route satCode (scanState 28 (a::w) (true::x) y v c) 3
      (scanState 28 w x (a::y) v c) := by
  have e := (take1 pc28 (a::w) (true::x) [y,flag v,c]).join (take0 pc34 (a::w) [x,y,flag v,c])
  cases a with
  | false => exact e.join (put2 pc35 w x y _)
  | true => exact e.join (put2 pc36 w x y _)

theorem restoreIndex (a : Bool) (w x y : Bits) (v : Bool) (c : Bits) :
    Route satCode (scanState 39 w x (a::y) v c) 2 (scanState 39 (a::w) x y v c) := by
  have e := take2 pc39 w x (a::y) [flag v,c]
  cases a with
  | false => exact e.join (put0 pc40 w [x,y,flag v,c])
  | true => exact e.join (put0 pc41 w [x,y,flag v,c])
#print axioms setFlag
#print axioms readSign
#print axioms shiftIndex
#print axioms restoreIndex
end SatReview.Gen.Hist.VM
