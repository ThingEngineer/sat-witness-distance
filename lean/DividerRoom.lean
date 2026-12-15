import DividerZeros
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def nextID (a : Plan) (j : Nat) := a.i + (8*widthD a)*j
structure Suitable (a : Plan) (d : Nat) : Prop where
  input : Trial.Ready d a.x
  length : a.x.length = widthD a
  keys : K (nextID a (widthD a)) ≤ d
  constants : K (a.e+2) ≤ d
  digits : (Forge.binary a.b).length ≤ d
  width : widthD a ≤ d

theorem nextIdEq (a : Plan) (j : Nat) : nextID a (j+1) = nextID a j + 8*widthD a := by
  rw [nextID,nextID,Nat.mul_succ,← Nat.add_assoc]

variable {a : Plan} {d : Nat}
theorem Suitable.bus (h : Suitable a d) : inputD a = a.x.reverse := by
  have l : a.x.reverse.length = widthD a := (revLength _ []).trans h.length
  rw [inputD,← l,takeExact]

theorem Suitable.busSize (h : Suitable a d) : (inputD a).length = widthD a := by
  rw [h.bus]
  exact (revLength _ []).trans h.length

theorem Suitable.atBit (h : Suitable a d) {j : Nat} (l : j < widthD a) :
    Trial.Fits d ((inputD a).getD j (consts a.e).zero) := by
  have k := h.busSize
  have b : j < (inputD a).length := by rw [k]; exact l
  have ready : Trial.Ready d (inputD a) := by rw [h.bus]; exact readyRev h.input
  exact ready _ (nextFrame _ _ _ b).right

theorem Suitable.bound (h : Suitable a d) {j : Nat} (l : j < widthD a) :
    K (nextID a j + 8*widthD a) ≤ d := by
  rw [← nextIdEq]
  exact Nat.le_trans (kMono (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) a.i)) h.keys
#print axioms nextIdEq
#print axioms Suitable.bus
#print axioms Suitable.busSize
#print axioms Suitable.atBit
#print axioms Suitable.bound
end SatReview.Gen.Hist.VM.Divider
