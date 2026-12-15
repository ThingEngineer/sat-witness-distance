import MaskSequence
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
theorem walkColumns {a : Data} {d i j : Nat} (h : Safe a d) (js : List Nat)
    (seq : consecutive js j) (l : j+js.length = a.r)
    (hi : K (i+2^a.r*js.length) ≤ d) (g v m : Bits) (r : Bank) :
    let z := columns a js i
    Forge.Walk d 17 go js.length
      (phase a g i j v ++ (markers js.length m::r))
      (phase a (tape (records a js i).gates g) z.next a.r
        (Grove.stream z.value.reverse v) ++ (m::r)) := by
  induction js generalizing i j g v with
  | nil =>
    have u : j = a.r := l
    rw [u]
    exact Forge.Walk.nil _ _ _ _
  | cons k js ih =>
    have n := consecutiveTail seq
    cases n.left
    have endIdx : k+1+js.length = a.r := by rw [Nat.succ_add]; exact l
    have room := Nat.le_trans (Nat.le_add_right (k+1) js.length) (Nat.le_of_eq endIdx)
    have eqn : i+2^a.r*(k::js).length = i+2^a.r+2^a.r*js.length := by
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2^a.r*js.length),← Nat.add_assoc]
    rw [eqn] at hi
    have b := Nat.le_trans (kMono (Nat.le_add_right _ _)) hi
    let c := column a.r a.xs a.f k i
    have keyEq : c.next+1 = i+2^a.r := columnKey a.xs a.f k h.short h.length b
    have le : c.next ≤ i+2^a.r := Nat.le_of_succ_le (Nat.le_of_eq keyEq)
    have rest := Nat.le_trans (kMono (Nat.add_le_add_right le (2^a.r*js.length))) hi
    let t := markers js.length m
    have p := once (phase a g i k v) t r (oneColumn h room b g v (t::r))
    have q := ih (i:=c.next) n.right endIdx rest
      (tape (columnTrace a.r a.xs a.f k i).gates g) (signal c.value v)
    have w := p.append q
    rw [Nat.add_comm 1] at w
    have f := recordsStep a k i js
    dsimp only at f ⊢
    rw [f.left,f.right.left,f.right.right,Start.nilEnd,tapeJoin,revSignal,Grove.streamJoin]
    exact w
#print axioms walkColumns
end SatReview.Gen.Hist.VM.Mask
