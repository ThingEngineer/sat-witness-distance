import AffineExit
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
open Iso.Budget
def resultCap (c d : Clock) (s : Nat) :=
  s+(packetClock.bound s+(c.bound s+s))+d.bound s

def resultBudget (c d : Clock) : Budget (resultCap c d) :=
  (Budget.size.add ((clockBudget packetClock).add
    ((clockBudget c).add Budget.size))).add (clockBudget d)

def finishBudget (c d : Clock) : Budget
    (fun s => d.bound s + (clipTime s (resultCap c d s)+1)) :=
  let s := Budget.size
  let a := (((fixed 6).mul s).add (fixed 2)).add (fixed 1)
  let t := (resultBudget c d).add (fixed 1)
  let e := ((fixed 2).mul s).add (fixed 1)
  (clockBudget d).add (((a.add t).add e).add (fixed 1))

theorem returnSize (C : Listing) (k j : Nat) (x : Bits) (v : Reply) :
    widthOf v ≤ mass (trialReturn C k j x v).data := by
  cases v with
  | miss => exact Nat.zero_le _
  | hit w => exact Nat.le_add_right _ _

theorem resultSize {c d : Clock} {C : Listing} {k j : Nat} {x y b : Bits} {v : Reply}
    (l : j ≤ leading x) (h : y.length ≤ packetClock.bound x.length)
    (t : b.length ≤ c.bound x.length)
    (r : Route C (sliced 0 x y b j (zeros k)) (d.bound x.length) (trialReturn C (k+1) j x v)) :
    widthOf v ≤ resultCap c d x.length := by
  have g := Nat.le_trans (returnSize _ _ _ _ _) (routeMass r)
  have e : mass (sliced 0 x y b j (zeros k)).data = x.length+(y.length+(b.length+j)) := by
    unfold sliced
    dsimp only
    rw [mass,mass,mass,mass,mass,mass,massZeros,tallyLen]
    rfl
  rw [e] at g
  exact Nat.le_trans g (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add h (Nat.add_le_add t (Nat.le_trans l (leadingLe x)))) _) _)
#print axioms returnSize
#print axioms resultSize
end SatReview.Gen.Hist.VM.Aff
