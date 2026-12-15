import KnowledgeBasis
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
theorem distinct (h : i ≠ j) : keyAt i ≠ keyAt j :=
  fun e => h (keyId (liftA (aux i)) (liftA (aux j)) (binInject e))
theorem odd (i j : Nat) : Forge.binary (2*i+1) ≠ keyAt j := by
  intro e
  have h : 2*i+1 = 2*j := binInject e
  have t : i = j := keyId (Gen.plain i) (liftA (aux j)) h
  rw [t] at h
  exact Nat.not_le_of_gt (Nat.lt_succ_self _) (Nat.le_of_eq h)
theorem start (a : Env) (c : Nat) : Low a c (Circuit.seed (a 0)) := by
  refine ⟨fun b => Ledger.self [] (a 0) b [],?_,?_⟩
  · intro i
    exact Ledger.other _ _ _ _ [] (odd i 0)
  · intro i p _
    exact Ledger.other _ _ _ _ [] (distinct (fun e => Nat.ne_of_lt p e.symm))
def assign (a : Env) (es : Table) (i : Nat) := Circuit.write (keyAt i) (a i) es
theorem assigned (a : Env) (es : Table) (i : Nat) : Known a (assign a es i) i :=
  fun b => Ledger.self _ _ b _
theorem save (a : Env) (es : Table) (h : c ≤ i) : Ext a c es (assign a es i) := by
  have m (j : Nat) (p : Known a es j) : Known a (assign a es i) j := by
    cases Nat.decEq j i with
    | isTrue e => rw [e]; exact assigned _ _ _
    | isFalse e => exact fun b => (Ledger.other _ _ _ _ _ (distinct e)).trans (p b)
  refine ⟨?_,m⟩
  intro u
  refine ⟨m 0 u.root,fun j => (Ledger.other _ _ _ _ _ (odd j i)).trans (u.odd j),?_⟩
  intro j l t
  exact (Ledger.other _ _ _ _ _ (distinct (Nat.ne_of_lt (Nat.lt_of_lt_of_le t h)))).trans (u.early j l t)
theorem next (a : Env) (es : Table) (h : c ≤ i) : Span a c i (i+1) es (assign a es i) := by
  refine ⟨save a es h,?_⟩
  intro n l t
  rw [Nat.le_antisymm (Nat.le_of_lt_succ t) l]
  exact assigned _ _ _
#print axioms distinct
#print axioms odd
#print axioms start
#print axioms assigned
#print axioms save
#print axioms next
end SatReview.Gen.Hist.VM.Knowledge
