import MapRankOrder
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem endCode (v : Bool) (x y : Bits) (r : Bank) :
    Route MapRank.code ⟨8+bit v,desk x y [] r⟩ 1 ⟨10,desk x y [v] r⟩ := by
  cases v with
  | false => exact push6 (show At MapRank.code 8 (.put 6 false 10) from rfl) _ _ _ _ _ _ _ _
  | true => exact push6 (show At MapRank.code 9 (.put 6 true 10) from rfl) _ _ _ _ _ _ _ _
theorem left (v : Bool) (y : Bits) (h : tidy y) (r : Bank) :
    Route MapRank.code ⟨bit v,desk [] y [] r⟩ 3
      ⟨10,desk [] (y.drop 1) [flag v 0 (Selector.val y)] r⟩ := by
  have a := pull4 (show At MapRank.code 0 (.take 4 2 4 5) from rfl) [] [] [] [] [] (y::[]::r)
  have b := pull4 (show At MapRank.code 1 (.take 4 3 6 7) from rfl) [] [] [] [] [] (y::[]::r)
  have c := pull5 (show At MapRank.code 2 (.take 5 8 9 9) from rfl) [] [] [] [] [] y ([]::r)
  have d := pull5 (show At MapRank.code 3 (.take 5 9 9 9) from rfl) [] [] [] [] [] y ([]::r)
  cases y with
  | nil =>
    cases v with
    | false => exact (a.join c).join (endCode false [] [] r)
    | true => exact (b.join d).join (endCode true [] [] r)
  | cons t y =>
    have p : 0 < Selector.val (t::y) := valLower h (i:=0) (Nat.succ_pos _)
    rw [flag,if_neg (Nat.ne_of_lt p),decide_eq_true p]
    cases v <;> cases t <;> first
      | exact (a.join c).join (endCode true [] y r)
      | exact (b.join d).join (endCode true [] y r)
theorem right (v a : Bool) (x : Bits) (h : tidy (a::x)) (r : Bank) :
    Route MapRank.code ⟨bit v,desk (a::x) [] [] r⟩ 3
      ⟨10,desk x [] [flag v (Selector.val (a::x)) 0] r⟩ := by
  have p : 0 < Selector.val (a::x) := valLower h (i:=0) (Nat.succ_pos _)
  rw [flag,if_neg (Ne.symm (Nat.ne_of_lt p)),decide_eq_false (Nat.not_lt_zero _)]
  have h0 := pull4 (show At MapRank.code 0 (.take 4 2 4 5) from rfl)
    [] [] [] [] (a::x) ([]::[]::r)
  have h1 := pull4 (show At MapRank.code 1 (.take 4 3 6 7) from rfl)
    [] [] [] [] (a::x) ([]::[]::r)
  have t0 := pull5 (show At MapRank.code 4 (.take 5 8 0 1) from rfl)
    [] [] [] [] x [] ([]::r)
  have t1 := pull5 (show At MapRank.code 5 (.take 5 8 0 0) from rfl)
    [] [] [] [] x [] ([]::r)
  have t2 := pull5 (show At MapRank.code 6 (.take 5 8 1 1) from rfl)
    [] [] [] [] x [] ([]::r)
  have t3 := pull5 (show At MapRank.code 7 (.take 5 8 0 1) from rfl)
    [] [] [] [] x [] ([]::r)

  have z := endCode false x [] r
  cases v <;> cases a <;> first
    | exact (h0.join t0).join z | exact (h0.join t1).join z
    | exact (h1.join t2).join z | exact (h1.join t3).join z
#print axioms endCode
#print axioms left
#print axioms right
end SatReview.Gen.Hist.VM.MapRank
