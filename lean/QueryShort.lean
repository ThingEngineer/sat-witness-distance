import QueryProbe
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def denied (r : Bank) : Bank := [true]::[]::[]::[]::[]::[]::r

theorem drainAt {P : Listing} {p j : Nat} (xs : Bank)
    (h : At P p (.take xs.length j p p)) (v : Bits) (r : Bank) :
    Route P ⟨p,xs++(v::r)⟩ (v.length+1) ⟨j,xs++([]::r)⟩ := by
  induction v with
  | nil => exact Route.one (Step.take xs [] r h)
  | cons a v ih =>
    rw [List.length_cons,Nat.add_comm (v.length+1) 1]
    cases a <;> exact (Route.one (Step.take xs (_::v) r h)).join ih

def probeTime (a k : Nat) := 5*a+2*k+5
theorem probeBad (a : Nat) (b v : Bits) (r : Bank) (h : b.length < a) :
    Runs probe (probing b a v r) (probeTime a v.length) (denied r) := by
  induction a generalizing b v with
  | zero => cases h
  | succ a ih =>
    cases b with
    | nil =>
      have s := (pull4 (show At probe 0 (.take 4 4 1 1) from rfl)
        [] [] [] [] (tally (a+1)) (v::r)).join
          (pull3 (show At probe 1 (.take 3 7 2 3) from rfl) _ _ _ [] _)
      have t := drainAt [[],[],[],[]] (show At probe 7 (.take 4 8 7 7) from rfl) (tally a) (v::r)
      rw [tallyLen] at t
      have u := drainAt [[],[],[],[],[]] (show At probe 8 (.take 5 9 8 8) from rfl) v r
      have w := put0 (show At probe 9 (.put 0 true 10) from rfl) [] ([]::[]::[]::[]::[]::r)
      refine (((s.join t).join u).join w).weaken ?_
      simp only [probeTime,Nat.mul_succ,Nat.succ_add,Nat.add_succ,Nat.add_assoc,Nat.zero_add]
      have e (i j : Nat) (x : 1 ≤ i) : j ≤ i*j := by
        have c := Nat.mul_le_mul_right j x
        rw [Nat.one_mul] at c
        exact c
      exact Nat.add_le_add (Nat.add_le_add (e 5 a (by decide)) (e 2 v.length (by decide))) (show 5 ≤ 10 by decide)
    | cons u b =>
      have z := (probeStep a b v r u).join (ih b (u::v) (Nat.le_of_succ_le_succ h))
      refine z.weaken ?_
      simp only [probeTime,List.length_cons,Nat.mul_succ,Nat.succ_add,Nat.add_succ,Nat.add_assoc,Nat.zero_add]
      exact Nat.le_refl _
#print axioms drainAt
#print axioms probeBad
end SatReview.Gen.Hist.VM.Query
