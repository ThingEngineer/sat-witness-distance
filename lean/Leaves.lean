import Columns
namespace SatReview.Gen

def allocateLeaves (r : Nat) := eachA (fun _ : Nat => special) (List.range (2^r))

theorem rangeAt {α : Type} (f : Nat → α) (d : α) (k : Nat) (tail : List Nat) (j : Nat) :
    ((List.range.loop k tail).map f).getD (k+j) d = (tail.map f).getD j d := by
  induction k generalizing j tail with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (k :: tail) (j+1)

theorem rangeGet {α : Type} (f : Nat → α) (d : α) (k : Nat) (tail : List Nat) (j : Nat)
    (hj : j < k) : ((List.range.loop k tail).map f).getD j d = f j := by
  induction k generalizing tail with
  | zero => exact False.elim (Nat.not_lt_zero _ hj)
  | succ k ih =>
    cases Nat.lt_or_ge j k with
    | inl h => exact ih (k :: tail) h
    | inr h =>
      have e := Nat.le_antisymm (Nat.le_of_lt_succ hj) h
      cases e
      exact rangeAt f d _ (_ :: tail) 0

theorem rangeSize (k : Nat) : (List.range k).length = k := by
  have go (j : Nat) (tail : List Nat) : (List.range.loop j tail).length = j + tail.length := by
    induction j generalizing tail with
    | zero => exact (Nat.zero_add _).symm
    | succ j ih => rw [List.range.loop,ih,List.length_cons,Nat.succ_add,Nat.add_succ]
  exact go k []

structure Fresh (i m : Nat) (p : Batch Signals 0) : Prop where
  next : p.next = i+m
  len : p.value.length = m
  before : early p.value p.next
  index : ∀ j, j < m → p.value.getD j root = aux (i+j)
  trivial : ∀ a, valid a p.rows

theorem freshList (i : Nat) (js : List Nat) :
    Fresh i js.length (eachA (fun _ : Nat => special) js i) := by
  induction js generalizing i with
  | nil => exact ⟨rfl,rfl,(by intro x hx; cases hx),(fun j hj => False.elim (Nat.not_lt_zero j hj)),
      fun _ => True.intro⟩
  | cons j js ih =>
    let p := eachA (fun _ : Nat => special) js (i+1)
    have q := ih (i+1)
    have en : p.next = i + (j :: js).length := by
      have h : p.next = (i+1)+js.length := q.next
      rw [h,Nat.succ_add,List.length_cons,Nat.add_succ]
    refine ⟨en,congrArg Nat.succ q.len,?_,?_,?_⟩
    · have h : early (aux i :: p.value) p.next := by
        intro x hx
        cases hx with
        | head =>
          rw [en,List.length_cons,Nat.add_succ]
          exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
        | tail _ ht => exact q.before _ ht
      exact h
    · intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        rw [Nat.add_succ,← Nat.succ_add]
        exact q.index k (Nat.lt_of_succ_lt_succ hk)
    · intro a
      exact (pairRows i special (eachA (fun _ : Nat => special) js) List.cons a).mpr
        ⟨extraLabel a i,q.trivial a⟩

theorem leafNames (r i : Nat) : Fresh i (2^r) (allocateLeaves r i) := by
  have e := freshList i (List.range (2^r))
  rw [rangeSize] at e
  exact e

theorem hotStable (xs : Signals) (t i : Nat) (a b : Env) (pos : 0 < i)
    (h : early xs i) (hp : hot a xs t) (same : preserve a b i) : hot b xs t := by
  have get (ys : Signals) (hy : early ys i) (j : Nat) (hj : j < ys.length) :
      (ys.getD j root).id < i := by
    induction ys generalizing j with
    | nil => exact False.elim (Nat.not_lt_zero _ hj)
    | cons y ys ih =>
      cases j with
      | zero => exact hy y (List.Mem.head _)
      | succ j => exact ih (fun z hz => hy z (List.Mem.tail _ hz)) j (Nat.lt_of_succ_lt_succ hj)
  refine ⟨hp.left,?_⟩
  intro j hj
  unfold active
  rw [sameAux a b i _ same (get xs h j hj),sameAux a b i root same pos]
  exact hp.right j hj

theorem makeHot (i m t : Nat) (p : Batch Signals 0) (h : Fresh i m p)
    (pos : 0 < i) (ht : t < m) (a : Env) :
    ∃ b, preserve a b i ∧ hot b p.value t := by
  let f := fun j : Nat => if j = t then av a root else !av a root
  let b := install a i f
  have hp : preserve a b i := fun j hj => if_pos hj
  refine ⟨b,hp,(by rw [h.len]; exact ht),?_⟩
  intro j hj
  rw [h.len] at hj
  unfold active
  have e : b (i+j) = f j := installed a i f j
  rw [h.index j hj,auxRead,e,sameAux a b i root hp pos]
  have r (x : Bool) : ((if j = t then x else !x) == x) = decide (j=t) := by
    cases Decidable.em (j=t) with
    | inl u => rw [if_pos u,decide_eq_true u]; cases x <;> rfl
    | inr u => rw [if_neg u,decide_eq_false u]; cases x <;> rfl
  exact r _

theorem hotUnique (i m t : Nat) (p : Batch Signals 0) (h : Fresh i m p)
    (pos : 0 < i) (a b : Env) (ha : hot a p.value t) (hb : hot b p.value t)
    (e : preserve a b i) : preserve a b p.next := by
  have inj (x y r : Bool) (eq : (x == r) = (y == r)) : x = y := by
    revert eq
    cases x <;> cases y <;> cases r <;> decide
  intro j hj
  cases Nat.lt_or_ge j i with
  | inl lt => exact e _ lt
  | inr ge =>
    cases Nat.le.dest ge with
    | intro k hk =>
      rw [h.next,← hk] at hj
      have small := Rank.cancelLt hj
      have le : k < p.value.length := by rw [h.len]; exact small
      have eq := (hb.right k le).trans (ha.right k le).symm
      unfold active at eq
      rw [h.index k small,auxRead,auxRead,sameAux a b i root e pos] at eq
      rw [← hk]
      exact inj _ _ _ eq

#print axioms rangeAt
#print axioms rangeGet
#print axioms rangeSize
#print axioms freshList
#print axioms leafNames
#print axioms hotStable
#print axioms makeHot
#print axioms hotUnique
end SatReview.Gen

