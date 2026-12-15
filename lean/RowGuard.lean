import Indicators
namespace SatReview.Gen.Hist
open Names
-- A row produces no fresh outputs but can impose a condition on old ones.
def writes (a : Env) (ys : Signals) (row : List Bool) :=
  ∀ j, j < ys.length → active a (ys.getD j root) = row.getD j false

def emitBit (ind : Aux) (row : List Bool) (jx : Nat × Aux) :=
  let l := if row.getD jx.fst false then jx.snd else inv jx.snd
  seqB (emitA (inv ind) (inv root) l) fun _ => emitA ind root (inv l)

theorem rowBit (a : Env) (i : Nat) (ind l : Aux) :
    valid a (seqB (emitA (inv ind) (inv root) l) (fun _ => emitA ind root (inv l)) i).rows ↔
    (active a ind = true → active a l = true) := by
  have t : valid a (seqB (emitA (inv ind) (inv root) l) (fun _ => emitA ind root (inv l)) i).rows ↔
      (av a (inv ind) || av a (inv root) || av a l) = true ∧
      (av a ind || av a root || av a (inv l)) = true :=
    ⟨fun e => ⟨e.left,e.right.left⟩,fun e => ⟨e.left,e.right,True.intro⟩⟩
  apply Iff.trans t
  rw [invVal,invVal,invVal]
  unfold active
  cases av a ind <;> cases av a root <;> cases av a l <;> decide

theorem writesExact (a : Env) (ys : Signals) (row : List Bool) (ind : Aux) (i : Nat) :
    (writeRow ys ind row i).next = i ∧
    (valid a (writeRow ys ind row i).rows ↔ (active a ind = true → writes a ys row)) := by
  let f := emitBit ind row
  let pred := fun jx : Nat × Aux => active a jx.snd = row.getD jx.fst false
  have auxLaw (ls : List (Nat × Aux)) : (eachA f ls i).next = i ∧
      (valid a (eachA f ls i).rows ↔ (active a ind = true → Every pred ls)) := by
    induction ls with
    | nil => exact ⟨rfl,⟨fun _ _ => True.intro,fun _ => True.intro⟩⟩
    | cons x xs ih =>
      have one : valid a (f x i).rows ↔ (active a ind = true → pred x) := by
        let b := row.getD x.fst false
        apply Iff.trans (rowBit a i ind (if b then x.snd else inv x.snd))
        exact ⟨fun h e => (matchBit a x.snd b).mp (h e),fun h e => (matchBit a x.snd b).mpr (h e)⟩
      refine ⟨ih.left,?_⟩
      apply Iff.trans (pairRows i (f x) (eachA f xs) List.cons a)
      exact ⟨fun h e => ⟨one.mp h.left e,ih.right.mp h.right e⟩,
        fun h => ⟨one.mpr (fun e => (h e).left),ih.right.mpr (fun e => (h e).right)⟩⟩
  have u := auxLaw ys.enum
  have v := enumEvery pred ys 0 root
  have eq : Every pred ys.enum ↔ writes a ys row := by
    apply Iff.trans v
    constructor
    · intro e j hj
      have h := e j hj
      rw [Nat.zero_add] at h
      exact h
    · intro e j hj
      rw [Nat.zero_add]
      exact e j hj
  have z := joinValid a (eachA f ys.enum i).rows []
  exact ⟨u.left,⟨fun h e => eq.mp (u.right.mp (z.mp h).left e),
    fun h => z.mpr ⟨u.right.mpr (fun e => eq.mpr (h e)),True.intro⟩⟩⟩

variable {i : Nat} {xs ys : Signals} {a b : Env}

theorem keepWrites (pos : 0 < i) (h : InScope allNames i ys) (e : preserve a b i)
    {row : List Bool} (z : writes a ys row) : writes b ys row := by
  intro j hj
  have t := inside h j (d:=root) (available pos false).anchor
  unfold active
  rw [sameAux a b i _ e t.left,sameAux a b i root e pos]
  exact z j hj

def guard (xs ys : Signals) (iy : Nat × List Bool) (a : Env) :=
  address a xs = iy.fst → writes a ys iy.snd

def emitRow (xs ys : Signals) (iy : Nat × List Bool) :=
  seqB (indicator (signsFor xs iy.fst)) fun ind => writeRow ys ind iy.snd

structure Guarded (i : Nat) (c : Build Unit 0) (P : Env → Prop) : Prop where
  run : Run allNames i c
  sound : ∀ a, valid a (c i).rows → P a
  extend : ∀ a, P a → ∃ b, preserve a b i ∧ valid b (c i).rows
  unique : ∀ a b, valid a (c i).rows → valid b (c i).rows → preserve a b i → preserve a b (c i).next

theorem guardMoves (pos : 0 < i) (hx : InScope allNames i xs) (hy : InScope allNames i ys)
    (iy : Nat × List Bool) (e : preserve a b i) (g : guard xs ys iy a) : guard xs ys iy b :=
  fun eq => keepWrites pos hy e (g ((sameAddress pos hx e).symm.trans eq))

theorem guardedRow (pos : 0 < i) (hx : InScope allNames i xs) (hy : InScope allNames i ys)
    (iy : Nat × List Bool) (lt : iy.fst < 2^xs.length) :
    Guarded i (emitRow xs ys iy) (guard xs ys iy) := by
  let c := indicator (signsFor xs iy.fst)
  let f := fun z => writeRow ys z iy.snd
  have q := indDet pos (signScope hx iy.fst)
  have t := writesExact (fun _ => false) ys iy.snd (c i).value (c i).next
  refine ⟨bindRun (f:=f) q.run (fun _ ij _ hz =>
      writeRun (available (Nat.lt_of_lt_of_le pos ij) false) (raiseScope hy ij) hz _),?_,?_,?_⟩
  · intro u h
    have e := (validSeq u c f i).mp h
    intro eq
    exact (writesExact u ys iy.snd (c i).value (c i).next).right.mp e.right
      ((indicatorExact u xs i iy.fst lt e.left).mpr eq)
  · intro u h
    cases q.existsFor u with
    | intro v ev =>
      refine ⟨v,ev.left,(validSeq v c f i).mpr ⟨ev.right,?_⟩⟩
      apply (writesExact v ys iy.snd (c i).value (c i).next).right.mpr
      intro on
      exact guardMoves pos hx hy iy ev.left h ((indicatorExact v xs i iy.fst lt ev.right).mp on)
  · intro u v hu hv same
    have z := q.unique u v ((validSeq u c f i).mp hu).left ((validSeq v c f i).mp hv).left same
    exact keepTo z (Nat.le_of_eq t.left)
#print axioms rowBit
#print axioms writesExact
#print axioms keepWrites
#print axioms guardMoves
#print axioms guardedRow
end SatReview.Gen.Hist
