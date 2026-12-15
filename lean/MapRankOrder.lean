import LongDivMap
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def flag (v : Bool) (i j : Nat) := if i = j then v else decide (i < j)
def low (v x y : Bool) := if x == y then v else y
theorem reduce (v x y : Bool) (i j : Nat) :
    flag v (bit x+2*i) (bit y+2*j) = flag (low v x y) i j := by
  have ls {m n : Nat} (b : Bool) (h : m < n) : flag b m n = true := by
    rw [flag,if_neg (Nat.ne_of_lt h),decide_eq_true h]
  have gt {m n : Nat} (b : Bool) (h : n < m) : flag b m n = false := by
    rw [flag,if_neg (Ne.symm (Nat.ne_of_lt h)),decide_eq_false (fun f => Nat.not_le_of_gt h (Nat.le_of_lt f))]
  cases Nat.lt_or_ge i j with
  | inl h => rw [ls _ (radixLt x y h),ls _ h]
  | inr h =>
    cases Nat.lt_or_ge j i with
    | inl k => rw [gt _ (radixLt y x k),gt _ k]
    | inr k =>
      rw [Nat.le_antisymm k h]
      have t : 0+2*j < 1+2*j := Nat.add_lt_add_right (by decide : 0 < 1) _
      have a : ∀ b i, flag b i i = b := fun b i => if_pos rfl
      cases x <;> cases y
      · rw [a,a]; rfl
      · exact (ls _ t).trans (a _ _).symm
      · exact (gt _ t).trans (a _ _).symm
      · rw [a,a]; rfl
def code : Listing :=
  [.take 4 2 4 5,.take 4 3 6 7,.take 5 8 9 9,.take 5 9 9 9,
   .take 5 8 0 1,.take 5 8 0 0,.take 5 8 1 1,.take 5 8 0 1,
   .put 6 false 10,.put 6 true 10]
def desk (x y z : Bits) (r : Bank) := arena (x::y::z::r)
theorem more (v a b : Bool) (x y : Bits) (r : Bank) :
    Route MapRank.code ⟨bit v,desk (a::x) (b::y) [] r⟩ 2
      ⟨bit (low v a b),desk x y [] r⟩ := by
  have h0 := pull4 (show At MapRank.code 0 (.take 4 2 4 5) from rfl)
    [] [] [] [] (a::x) ((b::y)::[]::r)
  have h1 := pull4 (show At MapRank.code 1 (.take 4 3 6 7) from rfl)
    [] [] [] [] (a::x) ((b::y)::[]::r)
  have t0 := pull5 (show At MapRank.code 4 (.take 5 8 0 1) from rfl)
    [] [] [] [] x (b::y) ([]::r)
  have t1 := pull5 (show At MapRank.code 5 (.take 5 8 0 0) from rfl)
    [] [] [] [] x (b::y) ([]::r)
  have t2 := pull5 (show At MapRank.code 6 (.take 5 8 1 1) from rfl)
    [] [] [] [] x (b::y) ([]::r)
  have t3 := pull5 (show At MapRank.code 7 (.take 5 8 0 1) from rfl)
    [] [] [] [] x (b::y) ([]::r)
  cases v <;> cases a <;> cases b <;> first
    | exact h0.join t0 | exact h0.join t1 | exact h1.join t2 | exact h1.join t3
#print axioms reduce
#print axioms more
end SatReview.Gen.Hist.VM.MapRank
