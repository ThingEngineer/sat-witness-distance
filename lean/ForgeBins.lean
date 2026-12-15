import ForgePerKey
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n : Nat}
def rings (gs : List (Group n)) := (gs.map internal).join
theorem ringsCons (g : Group n) (gs : List (Group n)) :
    rings (g::gs) = internal g ++ rings gs := rfl

def through (a : Bins n) (k : Nat) (h : k ≤ a.size) := rings (collect a k h [])

theorem ringsTail (a : Bins n) (k : Nat) (h : k ≤ a.size) (gs : List (Group n)) (t : Bits) :
    back (rings (collect a k h gs)) t = back (rings gs) (back (through a k h) t) := by
  induction k generalizing gs with
  | zero => rfl
  | succ k ih =>
    let g := a.get ⟨k,h⟩
    let l := Nat.le_of_succ_le h
    have u := ih l (g::gs)
    have v := ih l [g]
    rw [ringsCons,backAppend] at u v
    exact u.trans (congrArg (back (rings gs)) v.symm)

theorem throughStep (a : Bins n) (k : Nat) (h : k+1 ≤ a.size) (t : Bits) :
    back (through a (k+1) h) t =
      back (internal (Gen.bucket a k)) (back (through a k (Nat.le_of_succ_le h)) t) := by
  have u := ringsTail a k (Nat.le_of_succ_le h) [a.get ⟨k,h⟩] t
  have e : Gen.bucket a k = a.get ⟨k,h⟩ := getAt a.data k h []
  rw [ringsCons,backAppend] at u
  rw [e]
  exact u
#print axioms ringsCons
#print axioms ringsTail
#print axioms throughStep
end SatReview.Gen.Hist.VM.Forge
