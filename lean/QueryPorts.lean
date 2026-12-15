import QueryMove
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem transferRun {i j : Nat} (f : Bits → Bits → Bank)
    (a : ∀ y, Port i (fun x => f x y)) (b : ∀ x, Port j (f x)) (x y : Bits) :
    Runs (transfer i j) (f x y) (2*x.length+1) (f [] (rev x y)) := by
  have u : At (transfer i j) 0 (.take i 3 1 2) := rfl
  induction x generalizing y with
  | nil => exact popPort u (a y) []
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have z := popPort u (a y) (v::x)
    cases v with
    | false => exact (z.join (putPort (show At (transfer i j) 1 (.put j false 0)
        from rfl) (b x) y)).join (ih (false::y))
    | true => exact (z.join (putPort (show At (transfer i j) 2 (.put j true 0)
        from rfl) (b x) y)).join (ih (true::y))

theorem tallyRev (n : Nat) : rev (tally n) [] = tally n := by
  have t (a b : Nat) : rev (tally a) (tally b) = tally (b+a) := by
    induction a generalizing b with
    | zero => rfl
    | succ a ih =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih (b+1)
  exact (t n 0).trans (congrArg tally (Nat.zero_add _))
#print axioms transferRun
#print axioms tallyRev
end SatReview.Gen.Hist.VM.Query
