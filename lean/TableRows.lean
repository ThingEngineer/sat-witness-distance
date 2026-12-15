import RowGuard
namespace SatReview.Gen.Hist
open Names
variable {i : Nat} {xs ys : Signals} {α : Type}

theorem eachGuard {f : α → Build Unit 0} {P : α → Env → Prop} {ls : List α} {F : α → Prop}
    (all : Every F ls)
    (h : ∀ x, F x → ∀ j, i ≤ j → Guarded j (f x) (P x))
    (move : ∀ a b, preserve a b i → ∀ x, P x a → P x b) :
    Guarded i (forA ls f) (fun a => Every (fun x => P x a) ls) := by
  have run := forRun (p:=f) (S:=allNames) all (fun x e j g => (h x e j g).run)
  have ex (a : Env) : valid a (forA ls f i).rows ↔ valid a (eachA f ls i).rows := by
    have t := joinValid a (eachA f ls i).rows []
    exact ⟨fun e => (t.mp e).left,fun e => t.mpr ⟨e,True.intro⟩⟩
  induction ls generalizing i with
  | nil =>
    exact ⟨run,fun _ _ => True.intro,fun a _ => ⟨a,fun _ _ => rfl,True.intro⟩,fun _ _ _ _ e => e⟩
  | cons x ls ih =>
    let c := f x i
    have f0 := h x all.left i (Nat.le_refl _)
    have le : i ≤ c.next := f0.run.grows
    have tail := ih (i:=c.next) all.right (fun y e j p => h y e j (Nat.le_trans le p))
      (fun a b e => move a b (keepTo e le))
      (forRun (p:=f) (S:=allNames) all.right (fun y e j p => (h y e j (Nat.le_trans le p)).run))
      (by
        intro a
        have t := joinValid a (eachA f ls c.next).rows []
        exact ⟨fun e => (t.mp e).left,fun e => t.mpr ⟨e,True.intro⟩⟩)
    have eq (a : Env) : valid a (forA (x :: ls) f i).rows ↔
        valid a c.rows ∧ valid a (forA ls f c.next).rows := by
      apply Iff.trans (ex a)
      have t := joinValid a (eachA f ls c.next).rows []
      apply Iff.trans (pairRows i (f x) (eachA f ls) List.cons a)
      exact ⟨fun e => ⟨e.left,t.mpr ⟨e.right,True.intro⟩⟩,
        fun e => ⟨e.left,(t.mp e.right).left⟩⟩
    refine ⟨run,?_,?_,?_⟩
    · intro a ha
      have u := (eq a).mp ha
      exact ⟨f0.sound a u.left,tail.sound a u.right⟩
    · intro a ha
      cases f0.extend a ha.left with
      | intro b hb =>
        have u := everyMove (xs:=ls) (f:=fun x => P x a) (g:=fun x => P x b)
          ha.right (move a b hb.left)
        cases tail.extend b u with
        | intro v hv =>
          exact ⟨v,keepBoth hb.left (keepTo hv.left le),
            (eq v).mpr ⟨stableRows f0.run.rows hv.left hb.right,hv.right⟩⟩
    · intro a b ha hb e
      have u := (eq a).mp ha
      have v := (eq b).mp hb
      exact tail.unique a b u.right v.right (f0.unique a b u.left v.left e)

def matrix (xs ys : Signals) (b : Block) := forA b.rows.enum (emitRow xs ys)
def rowOK (b : Block) (xs : Signals) := b.rows.length = 2^xs.length
def chosen (a : Env) (b : Block) (xs : Signals) := b.rows.getD (address a xs) []

theorem matrixGuard (b : Block) (size : rowOK b xs) (pos : 0 < i)
    (hx : InScope allNames i xs) (hy : InScope allNames i ys) :
    Guarded i (matrix xs ys b) (fun a => writes a ys (chosen a b xs)) := by
  have f : Every (fun iy : Nat × List Bool => iy.fst < 2^xs.length) b.rows.enum := by
    apply (enumEvery _ b.rows 0 []).mpr
    intro j hj
    rw [Nat.zero_add]
    unfold rowOK at size
    rw [size] at hj
    exact hj
  have t := eachGuard (i:=i) (f:=emitRow xs ys) (P:=guard xs ys) f
    (fun x h _ ij => guardedRow (Nat.lt_of_lt_of_le pos ij) (raiseScope hx ij) (raiseScope hy ij) x h)
    (fun _ _ e x => guardMoves pos hx hy x e)
  refine ⟨t.run,?_,?_,t.unique⟩
  · intro a h
    have lt : address a xs < b.rows.length := by
      unfold rowOK at size
      rw [size]
      exact (addrBits a xs).left
    have z := (enumEvery (fun x => guard xs ys x a) b.rows 0 []).mp (t.sound a h) _ lt
    rw [Nat.zero_add] at z
    exact z rfl
  · intro a h
    apply t.extend
    apply (enumEvery _ b.rows 0 []).mpr
    intro j _
    rw [Nat.zero_add]
    intro e
    have eq : address a xs = j := e
    rw [← eq]
    exact h
#print axioms eachGuard
#print axioms matrixGuard
end SatReview.Gen.Hist
