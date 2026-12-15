import MapRankLookup
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {d : Nat} (f s z : Bits) (r : Bank)
def list (xs : List Nat) (z : Bits) := putList putNumber xs z
theorem search (xs : List Nat) (i : Nat) (h : i < xs.length) (l : (list xs z).length ≤ d) :
    ∃ ys : List Nat, (putNumber (xs.getD i 0) (list ys z)).length ≤ d ∧
      Forge.Walk d 7 MapRank.skip i (Quotas.desk (MapRank.head f s) (list xs z) i r)
        (Quotas.desk (MapRank.head f s) (true::putNumber (xs.getD i 0) (list ys z)) 0 r) := by
  induction xs generalizing i with
  | nil => cases h
  | cons n xs ih =>
    have u : (putNumber n (list xs z)).length ≤ d := Nat.le_of_succ_le l
    cases i with
    | zero => exact ⟨xs,u,Forge.Walk.nil _ _ _ _⟩
    | succ i =>
      match ih i (Nat.lt_of_succ_lt_succ h) (Nat.le_trans (numberMonotone _ _) u) with
      | ⟨ys,b,g⟩ =>
        let w := true::putNumber n (list xs z)
        have a := once [[],[],f,s,w,[],[]] (Roster.ticks i) r
          (dropOne f s r n _ i u)
        have t := a.append g
        rw [Nat.add_comm 1] at t
        exact ⟨ys,b,t⟩
theorem lookupOk (xs : List Nat) (i : Nat) (h : i < xs.length) (l : (list xs z).length ≤ d) :
    Good d MapRank.lookup (Quotas.desk (MapRank.head f s) (list xs z) i r)
      (found f s z (Forge.binary (xs.getD i 0)) r) := by
  match search f s z r xs i h l with
  | ⟨ys,b,g⟩ =>
    let w := true::putNumber (xs.getD i 0) (list ys z)
    let a := [[],[],f,s,w,[],[]]
    have p := Nat.le_trans (listMinimum putNumber numberMonotone xs z) l
    have k := Nat.le_trans (Nat.le_trans h (Nat.le_succ _)) (Nat.le_trans (Nat.le_add_right _ _) p)
    have y := Forge.Walk.exit a [] r g (Nat.le_of_succ_le k)
    exact (y.next (Forge.write d a [] r false)).next (MapRank.take f s z r _ ys b)
#print axioms search
#print axioms lookupOk
end SatReview.Gen.Hist.VM.MapRank
