import MatchRowFold
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def endpoint (p : Build Aux 0) (h : Logged p) (i : Nat) (g : Bits) (ys : Signals)
    (s : Bits) (r : Bank) :=
  station (tape (andLog p h ys i).gates g) (fold p ys i).next (fold p ys i).value [] s r
theorem walk {d : Nat} (xs : Signals) (n k i : Nat) (g : Bits) (r : Bank)
    (p : Build Aux 0) (h : Logged p)
    (a : Tile.signed xs) (b : Small xs d) (u : (outKey (p i).value).length ≤ d)
    (l : 2*((p i).next+xs.length) ≤ d) :
    Forge.Walk d 6 body xs.length
      (station (tape (h i).gates g) (p i).next (p i).value (bits n k xs.length) (outputBits xs []) r)
      (endpoint p h i g (signs xs n k) [false] r) := by
  induction xs generalizing p h k with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    let y := bitAt x (digit n k)
    let j := (p i).next
    let v : Logged (more p y) := seqLog h (fun _ => majLog _ _ _ _)
    have z : 2*(j+1+xs.length) ≤ d := by
      rw [Nat.add_right_comm j 1 xs.length]
      exact l
    have w := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_right (j+1) xs.length)) z
    have m := onceOk (p i).value x (digit n k) (tape (h i).gates g) (bits n (k+1) xs.length)
      (outputBits xs []) r u (b x (.head _)) w
    have c : (Signal.digit j).length ≤ d := Nat.le_trans (binSize _)
      (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ j)) w)
    have t := ih (k+1) (more p y) v (fun x hx => a x (.tail _ hx))
      (fun x hx => b x (.tail _ hx)) c z
    have e : tape (v i).gates g = emitted (p i).value y j (tape (h i).gates g) :=
      tapeJoin (h i).gates [Gate.maj (p i).value y (inv root) j false] g
    rw [e] at t
    have o := m.append t
    rw [Nat.add_comm 1] at o
    rw [List.length_cons,bitsStep,signStep x xs n k (a x (.head _))]
    exact o
#print axioms walk
end SatReview.Gen.Hist.VM.MatchRow
