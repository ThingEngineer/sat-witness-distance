import LaunchPower
namespace SatReview.Gen.Hist.VM.Launch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pair (i : Nat) := put i false ;; put i true
def row (x : Bank) (n : Nat) (a b c e u : Bits) (r : Bank) :=
  x ++ (Roster.ticks n::a::b::c::e::u::r)
theorem spin (d : Nat) (x : Bank) (n : Nat) (a b c e : Bits) (r : Bank) :
    Forge.Walk d x.length (pair (x.length+5)) n (row x n a b c e (body 0) r)
      (row x 0 a b c e (body n) r) := by
  have catAssoc (l y z : Bank) : (l++y)++z = l++(y++z) := by
    induction l with
    | nil => rfl
    | cons v l ih => exact congrArg (List.cons v) ih
  have aux (t : Nat) (u : Bits) :
        Good d (pair (x.length+5)) (row x t a b c e u r)
          (row x t a b c e (true::false::u) r) := by
      let z := [Roster.ticks t,a,b,c,e]
      have f := (Forge.write d (x++z) u r false).next (Forge.write d (x++z) (false::u) r true)
      rw [lenCat] at f
      rw [catAssoc,catAssoc] at f
      exact f
  have j (m t : Nat) :
        Forge.Walk d x.length (pair (x.length+5)) m (row x m a b c e (body t) r)
          (row x 0 a b c e (body (m+t)) r) := by
      induction m generalizing t with
      | zero => rw [Nat.zero_add]; exact Forge.Walk.nil _ _ _ _
      | succ m u =>
        rw [Nat.succ_add,← Nat.add_succ]
        have z := (once x (Roster.ticks m) (a::b::c::e::body t::r) (aux m (body t))).append (u (t+1))
        rw [Nat.add_comm 1 m] at z
        exact z
  exact j n 0
#print axioms spin
end SatReview.Gen.Hist.VM.Launch
