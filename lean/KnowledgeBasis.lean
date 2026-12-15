import CircuitRank
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
abbrev Table := Ledger.Entries
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
def keyAt (i : Nat) := Forge.binary (2*i)
def Known (a : Env) (es : Table) (i : Nat) :=
  ∀ b, Ledger.find (keyAt i) b es = a i
structure Low (a : Env) (c : Nat) (es : Table) : Prop where
  root : Known a es 0
  odd : ∀ i, Ledger.find (Forge.binary (2*i+1)) (!(a 0)) es = !(a 0)
  early : ∀ i, 0 < i → i < c → Ledger.find (keyAt i) (!(a 0)) es = !(a 0)
structure Ext (a : Env) (c : Nat) (es fs : Table) : Prop where
  low : Low a c es → Low a c fs
  keep : ∀ i, Known a es i → Known a fs i
structure Span (a : Env) (c i j : Nat) (es fs : Table) : Prop where
  ext : Ext a c es fs
  covers : ∀ k, i ≤ k → k < j → Known a fs k
theorem Ext.refl (a : Env) (c : Nat) (es : Table) : Ext a c es es :=
  ⟨fun h => h,fun _ h => h⟩
theorem Ext.join (p : Ext a c es fs) (q : Ext a c fs gs) : Ext a c es gs :=
  ⟨fun h => q.low (p.low h),fun n h => q.keep n (p.keep n h)⟩
theorem Span.refl (a : Env) (c i : Nat) (es : Table) : Span a c i i es es :=
  ⟨Ext.refl _ _ _,fun _ h l => False.elim (Nat.not_le_of_gt l h)⟩
theorem Span.join (p : Span a c i j es fs) (q : Span a c j k fs gs) :
    Span a c i k es gs := by
  refine ⟨p.ext.join q.ext,?_⟩
  intro n lo hi
  cases Nat.lt_or_ge n j with
  | inl t => exact q.ext.keep n (p.covers n lo t)
  | inr t => exact q.covers n t hi
theorem finish (p : Low a c es) (u : Span a c c j es fs) :
    Ledger.Valid fs a c j := by
  have v := u.ext.low p
  exact ⟨v.root _,v.odd,v.early,fun n h t => u.covers n h t _⟩
#print axioms Ext.refl
#print axioms Ext.join
#print axioms Span.refl
#print axioms Span.join
#print axioms finish
end SatReview.Gen.Hist.VM.Knowledge
