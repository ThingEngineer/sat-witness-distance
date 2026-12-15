import MaskSupply
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def maskAt (xs : Signals) (f : Nat → Nat) (j k : Nat) :=
  masked xs (fun t => digit (f t) j) k

theorem forwardPass {d j : Nat} (xs : Signals) (ys : List Nat) (f : Nat → Nat)
    (k : Nat) (p : Every positive xs) (q : small d xs) (h : supplies d ys f k xs.length)
    (hj : j+1 ≤ d) (g i v s a t : Bits) (r : Bank) :
    Forge.Walk d 7 item xs.length
      (line g i (Grove.stream xs []) v (markers xs.length [false]) s a t j ys r)
      (line g i [] (Grove.stream (maskAt xs f j k).reverse v)
        [false] (markers xs.length s) a t j [] r) := by
  induction xs generalizing k ys v s with
  | nil =>
    cases ys with
    | nil => exact Forge.Walk.nil _ _ _ _
    | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ h.left)
  | cons x xs ih =>
    let m := markers xs.length [false]
    let u := Grove.stream xs []
    have y := firstValue h
    have b := itemOk x ys g i u v m s a t r p.left q.left hj y.right
    rw [y.left] at b
    have w := once ([g,i,[],[],[],signal x u,v]) m
      (s::a::t::markers j [false]::table ys::r) b
    have n := ih (ys.drop 1) (k+1) p.right q.right (advanceSupply h)
      (signal (chosen x (digit (f k) j)) v) (true::s)
    have z := w.append n
    rw [Nat.add_comm 1,markersSucc] at z
    rw [maskAt,maskedCons,revSignal,streamJoin]
    exact z
#print axioms forwardPass
end SatReview.Gen.Hist.VM.Mask
