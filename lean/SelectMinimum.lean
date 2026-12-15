import SelectFloor
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
-- Exact integer certificates. No iteration over assignments or large strings.
set_option maxRecDepth 8192

def fitsCount (q : Chance) (N M : Nat) :=
  Walsh.addressBits (Walsh.dimension N M) (Walsh.sideLength q) ≤ N

theorem minimumAny {q : Chance} {N M : Nat} (h : fitsCount q N M) : 352393887745 ≤ N := by
  unfold fitsCount at h
  have inc {n k : Nat} (e : n ≤ N) (t : 2^k < Walsh.targetRows (Walsh.dimension n 0)) :=
    arityFloor h (widthFloor e (Nat.zero_le M) t)
  have a : 15288238081 ≤ N := inc (k:=39) (positiveN h) (by decide)
  have b : 310733438977 ≤ N := inc (k:=812) a (by decide)
  have c : 350865063937 ≤ N := inc (k:=917) b (by decide)
  exact inc (k:=921) c (by decide)

theorem minimumDense {q : Chance} {N M : Nat} (h : fitsCount q N M) (g : 2*N ≤ M) :
    367682125825 ≤ N := by
  unfold fitsCount at h
  have inc {n k : Nat} (e : n ≤ N) (t : 2^k < Walsh.targetRows (Walsh.dimension n (2*n))) :=
    arityFloor h (widthFloor e (Nat.le_trans (Nat.mul_le_mul_left 2 e) g) t)
  have a : 21785739265 ≤ N := inc (k:=56) (positiveN h) (by decide)
  have b : 330225942529 ≤ N := inc (k:=863) a (by decide)
  have c : 366153302017 ≤ N := inc (k:=957) b (by decide)
  have d : 367299919873 ≤ N := inc (k:=960) c (by decide)
  exact inc (k:=961) d (by decide)

theorem minimumQuery {q : Chance} {n : Nat} (g : CNF n) (j : Nat) (a : Bits)
    (h : fitsAddress q (encode g (j+1) a)) : 367682125825 ≤ vars n (j+1) := by
  have t : fitsCount q (vars n (j+1)) (encode g (j+1) a).length := h
  apply minimumDense t
  rw [encodeSize]
  exact clauseFloor _ _ _
#print axioms minimumAny
#print axioms minimumDense
#print axioms minimumQuery
end SatReview.Gen.Hist.VM.Selector
