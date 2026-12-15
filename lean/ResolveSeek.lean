import ResolveKey
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def buffer (g i c z w v u : Bits) : Bank := [g,i,c,z,w,v,u,[]]

theorem skipWalk {d : Nat} (g i c z w : Bits) (xs : Bus) (k : Nat) (s : Bits) (r : Bank)
    (h : (Splice.buf xs).length ≤ d) (l : k ≤ xs.length) :
    Forge.Walk d 8 Skip k
      (buffer g i c z w (Splice.buf xs) [] ++ (unary k s::r))
      (buffer g i c z w (Splice.buf (xs.drop k)) [] ++ ((false::s)::r)) := by
  induction k generalizing xs with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero k l)
    | cons x xs =>
      have v := Splice.splitBound h
      have a := SkipOk g i c z w (digitsOf x) (Splice.buf xs) (unary k s) r v.left
      have u := once (buffer g i c z w (Splice.buf (x::xs)) []) (unary k s) r a
      have t := u.append (ih xs v.right (Nat.le_of_succ_le_succ l))
      rw [Nat.add_comm 1] at t
      exact t

def takeKey := each 8 Skip ;; Key
theorem getOk {d : Nat} (g i c z : Bits) (xs : Bus) (k : Nat) (x : Wire) (s : Bits) (r : Bank)
    (h : (Splice.buf xs).length ≤ d) (l : k < xs.length) (u : k ≤ d) :
    Good d takeKey
      (buffer g i c z (Splice.buf xs) (Splice.buf xs) [] ++ (unary k s::r))
      (buffer g i c z (Splice.buf xs) [] (digitsOf (xs.getD k x)) ++ (s::r)) := by
  let w := Splice.buf xs
  have b := Forge.Walk.exit (buffer g i c z w (Splice.buf (xs.drop k)) []) s r (skipWalk g i c z w xs k s r h (Nat.le_of_lt l)) u
  have e := Splice.dropFits xs k h
  have y := (nextFrame xs k x l).left
  rw [y] at e
  rw [y] at b
  exact b.next (KeyOk g i c z w (digitsOf (xs.getD k x)) (Splice.buf (xs.drop (k+1)))
    s r (Splice.splitBound e).left (Splice.splitBound e).right)
#print axioms skipWalk
#print axioms getOk
end SatReview.Gen.Hist.VM.Resolve
