import QueryShort
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem probeGood (a : Nat) (b v : Bits) (r : Bank) (h : a ≤ b.length) :
    Runs probe (probing b a v r) (probeTime a v.length) (probing (rev v b) 0 [] r) := by
  induction a generalizing b v with
  | zero =>
    have t := pull4 (show At probe 0 (.take 4 4 1 1) from rfl) [] [] [] b [] (v::r)
    refine (t.join (probeRestore b v r)).weaken ?_
    rw [probeTime,Nat.mul_zero,Nat.zero_add,Nat.add_comm 1, Nat.add_assoc]
    exact Nat.add_le_add_left (by decide : 1+1 ≤ 5) _
  | succ a ih =>
    cases b with
    | nil => cases h
    | cons u b =>
      have z := (probeStep a b v r u).join (ih b (u::v) (Nat.le_of_succ_le_succ h))
      refine z.weaken ?_
      simp only [probeTime,List.length_cons,Nat.mul_succ,Nat.succ_add,Nat.add_succ,Nat.add_assoc,Nat.zero_add]
      exact Nat.le_refl _

def guardCode (P : Listing) : Listing :=
  [.take 0 2 1 1,.put 0 true (2+P.length)] ++ P.map (relocate 2)

theorem guardLen (P : Listing) : (guardCode P).length = 2+P.length := by
  rw [guardCode,lenCat,mapLen]; rfl

theorem skip (P : Listing) (r : Bank) :
    Runs (guardCode P) ([true]::r) 2 ([true]::r) := by
  unfold Runs
  rw [guardLen]
  exact (take0 (show At (guardCode P) 0 (.take 0 2 1 1) from rfl) [true] r).join
    (put0 (show At (guardCode P) 1 (.put 0 true (2+P.length)) from rfl) [] r)

theorem enter {P : Listing} {r z : Bank} {n : Nat} (h : Runs P ([]::r) n z) :
    Runs (guardCode P) ([]::r) (1+n) z := by
  have l := placed (guardCode P)
  unfold guardCode at l
  have t := (placedParts l).right
  unfold Runs
  rw [guardLen]
  exact (take0 (show At (guardCode P) 0 (.take 0 2 1 1) from rfl) [] r).join
    (h.atPC (p:=2) t)
#print axioms probeGood
#print axioms guardLen
#print axioms skip
#print axioms enter
end SatReview.Gen.Hist.VM.Query
