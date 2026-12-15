import RestoreRankDrop
namespace SatReview.Gen.Hist.VM.RestoreRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def count := each 4 Drop ;; wipe 4
def cells (x t : Bits) (n : Nat) (r : Bank) :=
  []::x::[]::[]::t::Roster.ticks n::[]::r
variable {d : Nat} (x z : Bits) (r : Bank)
theorem walk (xs : List Nat) (n : Nat) (l : (putList putNumber xs z).length ≤ d) :
    Forge.Walk d 4 Drop xs.length (cells x (putList putNumber xs z) n r)
      (cells x (false::z) (n+xs.length) r) := by
  induction xs generalizing n with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons y xs ih =>
    let t := putList putNumber xs z
    have u := Matrix.divide (Forge.binary y) t (Nat.le_of_succ_le l)
    have g := once [[],x,[],[]] (putNumber y t) (Roster.ticks n::[]::r)
      (DropOk x _ _ _ r u.left)
    have f := g.append (ih (n+1) u.right)
    rw [Nat.add_comm 1,Nat.succ_add] at f
    exact f
theorem countOk (xs : List Nat) (l : (putList putNumber xs z).length ≤ d) :
    Good d RestoreRank.count (cells x (putList putNumber xs z) 0 r)
      (cells x [] xs.length r) := by
  have h := walk x z r xs 0 l
  rw [Nat.zero_add] at h
  have p := Nat.le_trans (listMinimum putNumber numberMonotone xs z) l
  have a := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _) p)
  have g := Forge.Walk.exit [[],x,[],[]] z (Roster.ticks xs.length::[]::r) h a
  exact g.next (clearAt [[],x,[],[]] z _ (Nat.le_trans (Nat.le_add_left _ _) p))
#print axioms walk
#print axioms countOk
end SatReview.Gen.Hist.VM.RestoreRank
