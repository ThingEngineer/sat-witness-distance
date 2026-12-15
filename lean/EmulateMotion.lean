import EmulateCells
namespace SatReview.Gen.Hist.VM.Emulate
open Names Iso Aff Selector Schedule Query Forge TapeTM
def back (p i j t : Nat) : Listing :=
  Emulate.read p j (p+2) (p+2) (p+4) (p+6) ++
  (Emulate.write (p+2) i none t ++
    (Emulate.write (p+4) i (some false) t ++ Emulate.write (p+6) i (some true) t))

theorem backSize (p i j t : Nat) : (back p i j t).length = 8 := rfl

variable {P : Listing} {p i j t : Nat} {F : Bits → Bits → Bank}
theorem backOk (h : PairAt i j F) (x y : TapeTM.Cells) (l : Placed P p (back p i j t)) :
    Route P ⟨p,F (bits x) (bits y)⟩ 4
      ⟨t,F (bits (TapeTM.scan y::x)) (bits (rest y))⟩ := by
  have a := placedParts l
  have b := placedParts a.right
  have c := placedParts b.right
  have f := Emulate.get (h.right (bits x)) y a.left
  have g := h.left (bits (rest y))
  cases y with
  | nil => exact f.join (Emulate.put g none x b.left)
  | cons v y =>
    cases v with
    | none => exact f.join (Emulate.put g none x b.left)
    | some v =>
      cases v with
      | false => exact f.join (Emulate.put g (some false) x c.left)
      | true => exact f.join (Emulate.put g (some true) x c.right)

def startAt (p : Nat) : Edit → Nat
  | .left => p+2
  | _ => p
def action (p i j : Nat) (c : Symbol) (t : Nat) (u : Edit) :=
  (match u with
   | .left => Emulate.write p i c (p+2)
   | .right v => Emulate.write p j v t
   | .stay v => Emulate.write p i v t) ++ back (p+2) i j t

theorem actionSize (p i j : Nat) (c : Symbol) (t : Nat) (u : Edit) :
    (action p i j c t u).length = 10 := by
  cases u <;> rw [action,lenCat,backSize] <;> dsimp only <;> rw [Emulate.width]
#print axioms backSize
#print axioms backOk
#print axioms actionSize
end SatReview.Gen.Hist.VM.Emulate
