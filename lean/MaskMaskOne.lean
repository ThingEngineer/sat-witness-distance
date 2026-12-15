import MaskClear
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def item := GetLeaf ;; Forge.fork 12 field ;; CopyIndex ;; each 4 skipOne ;;
  Forge.fork 3 writeMask ;; Clear

def line (g i u v m s h t : Bits) (j : Nat) (ys : List Nat) (r : Bank) :=
  fieldBank g i [] [] u v m s h t (markers j [false]) ys r

theorem itemOk {d j : Nat} (x : Aux) (ys : List Nat) (g i u v m s h t : Bits) (r : Bank)
    (hp : positive x) (hx : short d x) (hj : j+1 ≤ d)
    (hy : (Forge.binary (ys.getD 0 0)).length ≤ d) :
    Good d item (line g i (signal x u) v m s h t j ys r)
      (line g i u (signal (chosen x (digit (ys.getD 0 0) j)) v) m (true::s) h t j (ys.drop 1) r) := by
  let w := markers j [false]
  let a := ys.getD 0 0
  let z := table (ys.drop 1)
  let b := evenKey x.id
  have l : w.length ≤ d := Nat.le_trans (Nat.le_of_eq (markersLen _ _)) hj
  have p := GetLeafOk x.id g i u v m s h t w (table ys) r hx
  have q := readField g i b u v m s h t w ys r hy
  have c := CopyIndexOk g i b (Forge.binary a) u v m s h t w z r l
  let tail := m::s::h::t::w::z::r
  have k := scans (Nat.le_of_succ_le hj) g i b a (u::v::tail)
  have e := chooseMask x.id a j g i u v tail hx
  have f := ClearOk g i b (remaining a (j+1)) u
    (signal (chosen (aux x.id) (digit a j)) v) m s (h::t::w::z::r)
    hx (Nat.le_trans (tailSize a (j+1)) hy)
  rw [positiveEq hp]
  exact p.next (q.next (c.next (k.next (e.next f))))
#print axioms itemOk
end SatReview.Gen.Hist.VM.Mask
