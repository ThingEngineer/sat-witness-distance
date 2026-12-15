import ForgePackedSize
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def maxSize (n t : Nat) :=
  fieldsCost (4*n+1) n (dataLimit n) (keyLimit n+1) t

theorem keyMono {n m : Nat} (a : n ≤ m) : keyLimit n ≤ keyLimit m :=
  Nat.mul_le_mul_left 2 (Nat.add_le_add_left a _)
theorem dataMono {n m : Nat} (a : n ≤ m) : dataLimit n ≤ dataLimit m :=
  Nat.succ_le_succ (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (keyMono a)) _) a)

theorem fitsInput (x : Input) (r : Bank) {n t : Nat} (h : (owners x).length ≤ n)
    (e : (pack r).length ≤ t) :
    (pack (arena (dataFor x r))).length ≤ maxSize n t := by
  rw [dataFor,packedSize]
  exact fieldsMono (Nat.succ_le_succ (Nat.mul_le_mul_left 4 (Nat.le_trans (rowCount x) h))) h
    (Nat.le_trans (ownerSize x) (dataMono h))
    (Nat.succ_le_succ (Nat.le_trans (keyRange x) (keyMono h))) e

open Iso.Budget
def cellFee {f g : Nat → Nat} (a : Budget f) (b : Budget g) :
    Budget (fun s => cellCost (f s) (g s)) :=
  together (together ((fixed 2).mul a) (fixed 1)) b

def inputFee {f g : Nat → Nat} (a : Budget f) (b : Budget g) :
    Budget (fun s => maxSize (f s) (g s)) :=
  let u := (fixed 2).mul (together (fixed 1) a)
  let v := together ((together ((fixed 2).mul u) (fixed 2)).mul a) (fixed 1)
  let w := together ((fixed 4).mul a) (fixed 1)
  together (fixed 4) (cellFee w (together (fixed 9)
    (cellFee a (cellFee v (together (fixed 1) (cellFee (together u (fixed 1)) b))))))

theorem quadratic : (inputFee Budget.size Budget.size).clock.power = 2 := rfl
#print axioms keyMono
#print axioms dataMono
#print axioms fitsInput
#print axioms quadratic
end SatReview.Gen.Hist.VM.Forge
