import DimensionsExact
namespace SatReview.Gen.Hist.VM.DetSeed
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem clause {n m : Nat} (l : n ≤ m) (c : List (Lit n)) (t : Bits) :
    putList putLit (c.map (padLiteral l)) t = putList putLit c t := by
  induction c with
  | nil => rfl
  | cons v c ih =>
    rw [List.map,putList,putList,ih]
    rfl

theorem payload {n m : Nat} (l : n ≤ m) (g : CNF n) :
    putList (putList putLit) (padSource l g) [] = putList (putList putLit) g [] := by
  unfold padSource
  induction g with
  | nil => rfl
  | cons v g ih =>
    rw [List.map,putList,putList,ih,clause]

theorem header (j n : Nat) (t : Bits) :
    markers j (unary n t) = unary (n+j) t := by
  induction j with
  | zero => rfl
  | succ j ih => rw [markers,ih,Nat.add_succ,unary]

theorem pad {n : Nat} (g : CNF n) (x : Axis) :
    markers (pairLength x) (putCNF g []) = putCNF (expanded g x) [] := by
  unfold expanded putCNF
  rw [header,payload]
  unfold extraFor pairLength
  rw [Nat.add_comm 1,Nat.add_assoc n]
#print axioms clause
#print axioms payload
#print axioms header
#print axioms pad
end SatReview.Gen.Hist.VM.DetSeed
