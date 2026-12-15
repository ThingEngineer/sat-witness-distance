import ChargeSum
namespace SatReview.Gen.Hist
open Names
variable {d n K : Nat} {w : Coeff}

theorem rowMoment (h : direction d K w) (k : Nat) (t : Nat) (ht : t < n) :
    let μ := matrixSpace d n
    Tight k (μ.total (fun u => square (rowGap w d u t)*(sumEnergy w d n u)^k))
      (μ.total (fun u => coeffSize d w*billPower k (rowGap w d u t) (sumEnergy w d n u))) := by
  let μ := matrixSpace d n
  have a := tightSum d (fun i => μ.total (paidAt w d n k i t))
    (fun i => μ.total (owedAt w d n k i t)) (fun _ hi => averageEntry k h hi ht)
  have p := totalSum μ d (fun u i => paidAt w d n k i t u)
  have q := totalSum μ d (fun u i => owedAt w d n k i t u)
  have l := totalEq μ _ _ (totalPaid w d n k t)
  have r := totalEq μ _ _ (totalOwed w d n k t)
  rw [μ.add] at l r
  rw [← p,← q,l,r] at a
  exact tightRemove a

theorem allPower (w : Coeff) (d n k : Nat) (u : Draw) :
    sumFirst (fun t => billPower k (rowGap w d u t) (sumEnergy w d n u)) n =
      (n+4*k)*(sumEnergy w d n u)^k := by
  unfold billPower surcharge
  rw [addSums,addConst,scaleSum,sumScaleRight,Rank.addProduct n]
  cases k with
  | zero => rw [Nat.mul_zero,Nat.zero_mul,Nat.zero_mul]
  | succ k =>
    have e : sumFirst (fun t => square (rowGap w d u t)) n = sumEnergy w d n u := rfl
    rw [e,Nat.mul_comm (sumEnergy w d n u) ((sumEnergy w d n u)^(_-1))]
    rfl

def rawMoment (w : Coeff) (d n k : Nat) :=
  (matrixSpace d n).total (fun u => (sumEnergy w d n u)^k)

theorem powerRecurrence (h : direction d K w) (n k : Nat) :
    Tight k (rawMoment w d n (k+1)) ((coeffSize d w*(n+4*k))*rawMoment w d n k) := by
  let μ := matrixSpace d n
  let f := fun u t => square (rowGap w d u t)*(sumEnergy w d n u)^k
  let g := fun u t => coeffSize d w*billPower k (rowGap w d u t) (sumEnergy w d n u)
  have a := tightSum n (fun t => μ.total (fun u => f u t)) (fun t => μ.total (fun u => g u t))
    (fun t ht => rowMoment h k t ht)
  have l (u : Draw) : sumFirst (f u) n = (sumEnergy w d n u)^(k+1) := by
    rw [sumScaleRight (fun t => square (rowGap w d u t)) ((sumEnergy w d n u)^k),
      Nat.pow_succ,Nat.mul_comm]
    rfl
  have r (u : Draw) : sumFirst (g u) n = coeffSize d w*(n+4*k)*(sumEnergy w d n u)^k := by
    rw [scaleSum (fun t => billPower k (rowGap w d u t) (sumEnergy w d n u)),
      allPower,Rank.reassoc]
  rw [← totalSum μ n f,← totalSum μ n g,totalEq μ _ _ l,totalEq μ _ _ r,totalScale] at a
  exact a

#print axioms rowMoment
#print axioms allPower
#print axioms powerRecurrence
end SatReview.Gen.Hist
