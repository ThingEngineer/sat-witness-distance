import SourceLevel
namespace SatReview.Gen.Hist.Iso
open Names
-- One extension, measured pointwise on all declared positions.
structure Fiber (n : Nat) {m : Nat} (g : CNF m) (P : Assignment → Prop) : Prop where
  within : n ≤ m
  sound : ∀ a, Accept g a → P a
  lift : ∀ a, P a → ∃ c, Accept g c ∧ agree n a c
  single : ∀ a c, Accept g a → Accept g c → agree n a c → agree m a c

variable {n m : Nat} {g : CNF m} {P : Assignment → Prop}

theorem initialFiber (g : CNF n) : Fiber n g (Accept g) :=
  ⟨Nat.le_refl _,fun _ h => h,fun a h => ⟨a,h,fun _ _ => rfl⟩,fun _ _ _ _ h => h⟩

theorem newFiber (f : Fiber n g P) (h : CNF (m+1)) (value : Assignment → Bool)
    (loc : ∀ a c, agree m a c → value a = value c)
    (spec : ∀ a, Accept h a ↔ Accept g a ∧ a m = value a) : Fiber n h P := by
  refine ⟨Nat.le_trans f.within (Nat.le_succ _),fun a s => f.sound a ((spec a).mp s).left,?_,?_⟩
  · intro a p
    cases f.lift a p with
    | intro b u =>
      let c := fun i => if i = m then value b else b i
      have v : agree m b c := by
        intro i l
        exact (if_neg (Nat.ne_of_lt l)).symm
      have e : c m = value b := if_pos rfl
      exact ⟨c,(spec _).mpr ⟨onlyDeclared g b c v u.left,e.trans (loc b c v)⟩,
        fun i l => (u.right i l).trans (v i (Nat.lt_of_lt_of_le l f.within))⟩
  · intro a c u v t
    have r := (spec a).mp u
    have s := (spec c).mp v
    have w := f.single _ _ r.left s.left t
    intro i l
    cases Nat.lt_or_ge i m with
    | inl lt => exact w i lt
    | inr ge =>
      rw [Nat.le_antisymm (Nat.le_of_lt_succ l) ge]
      exact r.right.trans ((loc _ _ w).trans s.right.symm)

theorem cutFiber (f : Fiber n g P) (h : CNF m) (Q : Assignment → Prop)
    (loc : ∀ a c, agree n a c → Q a → Q c)
    (spec : ∀ a, Accept h a ↔ Accept g a ∧ Q a) : Fiber n h (fun a => P a ∧ Q a) := by
  refine ⟨f.within,fun a s => ⟨f.sound a ((spec a).mp s).left,((spec a).mp s).right⟩,?_,
    fun a c u v => f.single _ _ ((spec a).mp u).left ((spec c).mp v).left⟩
  intro a p
  cases f.lift a p.left with
  | intro c v => exact ⟨c,(spec c).mpr ⟨v.left,loc a c v.right p.right⟩,v.right⟩
#print axioms initialFiber
#print axioms newFiber
#print axioms cutFiber
end SatReview.Gen.Hist.Iso
