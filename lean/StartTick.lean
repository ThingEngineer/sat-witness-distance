import StartSelect
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def ceiling (e : Nat) := K (lengthID e)
theorem below {e j d : Nat} (h : ceiling e ≤ d) (l : j ≤ widthOf e) :
    K (freshAt e j) ≤ d :=
  Nat.le_trans (kMono (Nat.add_le_add_left (Nat.mul_le_mul_left 5 l) (e+3))) h

theorem baseRoom {e d : Nat} (h : ceiling e ≤ d) : K (e+3) ≤ d :=
  below h (Nat.zero_le _)
theorem carryRoom {e j d : Nat} (h : ceiling e ≤ d) (l : j ≤ widthOf e) :
    K (cID e j) ≤ d := by
  cases j with
  | zero => exact earlier (baseRoom h)
  | succ j =>
    have b := below h l
    rw [tickNext] at b
    exact earlier b

def tick := Forge.fork 10 pickY ;; sumCode
def rowState (e v j : Nat) (g : Bits) (x : Wire) (r : Bank) :=
  lane (tape (adder e v j) g) (freshAt e j) (cID e j) x e [] (remaining v j) r

theorem tickOk {d e : Nat} (h : ceiling e ≤ d) (v j : Nat) (l : j < widthOf e)
    (g : Bits) (r : Bank) :
    Good d tick (rowState e v j g (rankWire e j) r)
      (rowState e v (j+1) g (rankWire e j) r) := by
  have z := earlier (baseRoom h)
  have a := selectOk z (freshAt e j) (cID e j) (rankWire e j) (tape (adder e v j) g) v j r
  have b := below h l
  rw [tickNext] at b
  have t := wireShort z v j
  rw [digitId] at t
  have u := sumOk (freshAt e j) (cID e j) (yID e (digit v j)) (rankWire e j)
    (tape (adder e v j) g) (valKey (e+1)) (valKey (e+2)) (remaining v (j+1)::r)
    (rankShort z _) t (keyShort (carryRoom h (Nat.le_of_lt l))) b
  rw [rankPositive] at u
  rw [rowState,rowState,tickNext,adder,tapeJoin,sliceGates,digitId,carryId]
  exact a.next u
#print axioms below
#print axioms baseRoom
#print axioms carryRoom
#print axioms tickOk
end SatReview.Gen.Hist.VM.Start
