import OracleReturn
namespace SatReview.Gen.Hist.VM
open Names
open Iso Iso.Budget
def oracleCode (m : Program) :=
  counter m.clock ++ (executeBlock m.code).map (relocate (counter m.clock).length)
def oracleTime (c : Clock) (s : Nat) := counterTime c s + blockTime s (c.bound s)
def oracleBudget (c : Clock) : Budget (oracleTime c) :=
  let t := clockBudget c
  let s2 := timesK 2 Budget.size
  let t2 := timesK 2 t
  let one := fixed 1
  let move := ((s2.add s2).add t2).add t2
  let z := ((t.add (Budget.size.add (fixed 0))).add t2).add one
  (counterBudget c).add ((move.add one).add (t2.add (z.add (z.add z))))

theorem oracleRun (m : Program) (x : Bits) (r : Bank) :
    Route (oracleCode m) (counting 0 x 0 r) (oracleTime m.clock x.length)
      (returned (oracleCode m).length (run m x []).snd r) := by
  have l := placed (oracleCode m)
  unfold oracleCode at l
  have h := placedParts l
  have v := h.right
  rw [Nat.zero_add] at v
  have a := counterRun m.clock h.left x r
  have z := shiftRoute (p:=(counter m.clock).length) v (blockRun m.code x (tally (fuel m x)) r)
  rw [tallyLen,zeroTape] at z
  unfold oracleCode
  rw [lenCat,mapLen]
  exact a.join z

theorem oracleOutput (m : Program) (x : Bits) (r : Bank) (n : Nat) :
    ∃ y, Route (oracleCode m) (counting 0 x 0 r) ((oracleBudget m.clock).clock.bound x.length)
      (returned (oracleCode m).length y r) ∧
      ∀ i : Fin n, readBit y i.val = output m x [] n i :=
  ⟨_,(oracleRun m x r).weaken ((oracleBudget m.clock).covers _),fun _ => rfl⟩
#print axioms oracleRun
#print axioms oracleOutput
end SatReview.Gen.Hist.VM
