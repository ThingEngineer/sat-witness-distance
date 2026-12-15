import ForgeExternal
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def rowsCode := put 9 false ;; each 0 twiceRow ;; wipe 1
def beginRows (rs : Rows) (n : Nat) (r : Bank) :=
  rowBank (signs rs) 0 [] (tally n::r)

theorem rowsOk {n d : Nat} (l : n ≤ d) (rs : Rows) (h : 0+6*rs.length ≤ n) (r : Bank) :
    Good d rowsCode (beginRows rs n r)
      (unsorted n (back (external n rs 0 h) [false]) r) := by
  let u := tally n::r
  let s := back (external n rs 0 h) [false]
  let j := 0+6*rs.length
  have k : rs.length ≤ d := by
    have t := Nat.mul_le_mul_right rs.length (show 1 ≤ 6 by decide)
    rw [Nat.one_mul] at t
    exact Nat.le_trans t (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans h l))
  have p := write d [signs rs,[],[],[],[],[],[],[],[]] [] u false
  have z := Walk.exit [] [] (binary j::[]::[]::[]::[]::[]::[]::[]::s::u)
    (externalWalk l rs 0 h [false] u) k
  have e := clearAt [[]] (binary j) ([]::[]::[]::[]::[]::[]::[]::s::u)
    (Nat.le_trans (binSize j) (Nat.le_trans h l))
  exact p.next (z.next e)
#print axioms rowsOk
end SatReview.Gen.Hist.VM.Forge
