import KnowledgeMatrix
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
theorem allGet {α : Type} (f : α → Prop) (z : α) (xs : List α)
    (h : ∀ n, n < xs.length → f (xs.getD n z)) : Every f xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    exact ⟨h 0 (Nat.succ_pos _),ih (fun n hn => h (n+1) (Nat.succ_lt_succ hn))⟩
theorem lower {p : Batch Signals 0} (h : Fresh i j p) (b : c ≤ i) : Knowledge.after c p.value := by
  apply allGet _ Gen.root
  intro n l
  rw [h.len] at l
  rw [h.index n l]
  exact Nat.le_trans b (Nat.le_add_right _ _)
theorem fill {p : Batch Signals 0} (h : Fresh i j p)
    (r : ∀ n, n < p.value.length → Known a fs (p.value.getD n Gen.root).id)
    (u : Span a c p.next k es fs) : Span a c i k es fs := by
  refine ⟨u.ext,?_⟩
  intro n lo hi
  cases Nat.lt_or_ge n p.next with
  | inr l => exact u.covers n l hi
  | inl l =>
    cases Nat.le.dest lo with
    | intro m eq =>
      rw [← eq,h.next] at l
      have t : m < j := Rank.cancelLt l
      have e := r m (by rw [h.len]; exact t)
      rw [h.index m t,eq] at e
      exact e
theorem reserve (w : Bits) (i : Nat) (es : Table) :
    Knowledge.run (Columns.log w i).gates es = es := by
  induction w generalizing i with
  | nil => rfl
  | cons x w ih =>
    have t : (Columns.log (x::w) i).gates =
        Gate.alloc (liftA (aux i))::(Columns.log w (i+1)).gates :=
      congrArg (List.cons _) (Tile.emptyRight _)
    rw [t]
    exact ih (i+1)
#print axioms allGet
#print axioms lower
#print axioms fill
#print axioms reserve
end SatReview.Gen.Hist.VM.Knowledge
