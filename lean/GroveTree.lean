import GroveLevel
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def logs (s : Bool) (xs : Signals) (j i : Nat) :=
  (stepLog (p:=fun _ => level s) (x:=xs) (n:=j) (fun _ => levelLog s) i).gates

theorem treeRecords (s : Bool) (xs : Signals) (j i : Nat) :
    (treeLog j s xs i).gates = logs s xs j i := Start.nilEnd _

theorem nextLog (s : Bool) (xs : Signals) (j i : Nat) :
    let t := levels s xs j i
    logs s xs (j+1) i = logs s xs j i ++ (levelLog s t.value t.next).gates := rfl

theorem timesTwo (k : Nat) : 2^(k+1) = 2^k+2^k := by
  rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]

structure LevelInv (d i r k : Nat) (xs : Signals) (j : Nat) : Prop where
  size : xs.length = 2^k
  fits : small d xs
  index : j+2^k = i+2^r

theorem nodeRoom {d i r k j : Nat} {xs : Signals}
    (h : LevelInv d i r (k+1) xs j) (l : K (i+2^r) ≤ d) :
    K (j+2^k) ≤ d := by
  have e := h.index
  rw [timesTwo,← Nat.add_assoc] at e
  rw [← e] at l
  exact Nat.le_trans (kMono (Nat.le_add_right _ _)) l

theorem halfWidth {d i r k j : Nat} {xs : Signals}
    (h : LevelInv d i r (k+1) xs j) (l : K (i+2^r) ≤ d) : 2^k ≤ d := by
  have b := nodeRoom h l
  have u := Nat.mul_le_mul_right (j+2^k) (by decide : 1 ≤ 2)
  rw [Nat.one_mul] at u
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans u (Nat.le_of_succ_le b))
#print axioms treeRecords
#print axioms nextLog
#print axioms timesTwo
#print axioms nodeRoom
#print axioms halfWidth
end SatReview.Gen.Hist.VM.Grove
