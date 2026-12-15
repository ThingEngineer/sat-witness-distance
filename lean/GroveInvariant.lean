import GroveTree
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem levelsInv {d i r : Nat} {xs : Signals} (s : Bool)
    (sizeEq : xs.length = 2^r) (h : small d xs) (l : K (i+2^r) ≤ d)
    (j k : Nat) (e : j+k = r) :
    let t := levels s xs j i
    LevelInv d i r k t.value t.next := by
  induction j generalizing k with
  | zero =>
    rw [Nat.zero_add] at e
    rw [e]
    exact ⟨sizeEq,h,rfl⟩
  | succ j ih =>
    rw [Nat.succ_add] at e
    have u := ih (k+1) e
    let t := levels s xs j i
    have count : t.value.length = 2^k+2^k := u.size.trans (timesTwo k)
    have b := layerReady s _ t.value count (nodeRoom u l)
    have z : (level s t.value t.next).next + 2^k = i+2^r := by
      rw [b.left,Nat.add_assoc,← timesTwo]
      exact u.index
    exact ⟨b.right.left,b.right.right,z⟩

theorem treeWalk {d i r : Nat} {xs : Signals} (s : Bool)
    (sizeEq : xs.length = 2^r) (h : small d xs) (l : K (i+2^r) ≤ d)
    (j k : Nat) (e : j+k = r) (g m : Bits) (rest : Bank) :
    let t := levels s xs j i
    Forge.Walk d 9 (half s) j (stage g i xs ++ (markers j m::rest))
      (stage (tape (logs s xs j i) g) t.next t.value ++ (m::rest)) := by
  induction j generalizing k m with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    rw [Nat.succ_add] at e
    have u := levelsInv s sizeEq h l j (k+1) e
    let a := levels s xs j i
    let z := tape (logs s xs j i) g
    have v := halfOk s (2^k) a.value (u.size.trans (timesTwo k)) (nodeRoom u l) u.fits
      (halfWidth u l) z (m::rest)
    have t := once (stage z a.next a.value) m rest v
    rw [← markersSucc,nextLog,tapeJoin]
    exact (ih (k+1) e (true::m)).append t
#print axioms levelsInv
#print axioms treeWalk
end SatReview.Gen.Hist.VM.Grove
