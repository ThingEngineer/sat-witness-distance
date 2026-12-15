import EmitSATStart
namespace SatReview.Gen.Hist.VM.EmitSAT
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
def pred {n : Args → Nat} (e : Expr n) : Expr (fun a => n a-1) :=
  ⟨connect e.listing (Aff.discard 4),_,e.cost.add (Fee.fixed 1),
    e.size.less (fun a => Nat.sub_le _ _),fun a z s r => by
      apply Runs.thenRun (e.run a z s r)
      have v := pull4 (show At (Aff.discard 4) 0 (.take 4 1 1 1) from rfl)
        z (Tableau.stem a.x) [] [] (tally (n a)) ([]::[]::s::fields a r)
      cases h : n a <;> rw [h] at v <;> exact v⟩

theorem shiftBatch (f : Nat → Clauses.Rows) (n : Nat) :
    Clauses.batch f (n+1) = Clauses.batch (fun k => f (k+1)) n ++ f 0 := by
  have assoc (a b c : Clauses.Rows) : (a++b)++c = a++(b++c) := by
    induction a with
    | nil => rfl
    | cons x a ih => exact congrArg (List.cons x) ih
  induction n with
  | zero =>
    have h (a : Clauses.Rows) : a++[] = a := by
      induction a with
      | nil => rfl
      | cons v a e => exact congrArg (List.cons v) e
    exact h (f 0)
  | succ n ih =>
    exact (congrArg (fun a => f (n+1) ++ a) ih).trans (assoc _ _ _).symm

theorem split (p : Tableau.Spec) (x : Bits) (f : Nat → Clauses.Rows) :
    Clauses.batch (fun k => f (k+1)) (Tableau.cells p x-1) ++ f 0 =
      Clauses.batch f (Tableau.cells p x) := by
  rw [← shiftBatch]
  have l : 0 < Tableau.cells p x := by
    unfold Tableau.cells
    rw [← stemLength]
    exact Nat.lt_of_lt_of_le (Nat.succ_pos x.length)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
  rw [cancelSub l]

def fixed {f : Nat → Args → Clauses.Rows} (w : ∀ k, Prints (f k)) :
    (n : Nat) → Prints (fun a => Clauses.batch (fun k => f k a) n)
  | 0 => blank
  | n+1 => UnaryCalc.join (w n) (fixed w n)
#print axioms shiftBatch
#print axioms split
end SatReview.Gen.Hist.VM.EmitSAT
