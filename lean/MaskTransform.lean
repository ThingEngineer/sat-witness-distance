import MaskInvert
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def transform := put 8 false ;; each 7 item ;; backward ;; eat 12

def input (g : Bits) (i : Nat) (xs : Signals) (h t : Bits) (j : Nat)
    (ys : List Nat) (r : Bank) :=
  Grove.stage g i xs ++ (h::t::markers j [false]::table ys::r)
def output (g : Bits) (i : Nat) (xs : Signals) (h t : Bits) (j : Nat) (r : Bank) :=
  Grove.stage g i xs ++ (h::t::markers j [false]::[]::r)

theorem transformOk {d j : Nat} (xs : Signals) (ys : List Nat) (f : Nat → Nat)
    (p : Every positive xs) (q : small d xs) (h : supplies d ys f 0 xs.length)
    (hj : j+1 ≤ d) (len : xs.length ≤ d) (g : Bits) (i : Nat) (a t : Bits) (r : Bank) :
    Good d transform (input g i xs a t j ys r)
      (output g i (maskAt xs f j 0) a t j r) := by
  let z := maskAt xs f j 0
  let m := markers j [false]
  let tail := a::t::m::[false]::r
  have b := maskSafe xs f j 0 q
  have pre := write d (station g i (Grove.stream xs []) [] ++ [markers xs.length [false]])
    [] (a::t::m::table ys::r) false
  have firstRun := forwardPass xs ys f 0 p q h hj g (evenKey i) [] [false] a t r
  have front := Forge.Walk.exit (station g i [] (Grove.stream z.reverse []))
    [] (markers xs.length [false]::tail) firstRun len
  have l : z.length ≤ d := Nat.le_trans (Nat.le_of_eq b.right) len
  have secondRun := backwardOk z b.left l g i tail
  have eqn : markers z.length [false] = markers xs.length [false] :=
    congrArg (fun n => markers n [false]) b.right
  rw [eqn] at secondRun
  have endRun := dropBit d (Grove.stage g i z ++ [a,t,m]) [] r false
  exact pre.next (front.next (secondRun.next endRun))
#print axioms transformOk
end SatReview.Gen.Hist.VM.Mask
