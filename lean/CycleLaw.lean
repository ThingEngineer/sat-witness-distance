import Accounting
namespace SatReview.Gen
variable {n : Nat}
abbrev Group (n : Nat) := List (Fin n)
def uniform (v : Env) (xs : Group n) := ∀ i, i ∈ xs → ∀ j, j ∈ xs → v i.val = v j.val

theorem revMember {α : Type} (i : α) (xs ys : List α) :
    i ∈ List.reverseAux xs ys ↔ i ∈ xs ∨ i ∈ ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; exact Or.inr h
    · intro h
      cases h with
      | inl t => cases t
      | inr t => exact t
  | cons x xs ih =>
    constructor
    · intro h
      cases (ih (x :: ys)).mp h with
      | inl p => exact Or.inl (List.Mem.tail _ p)
      | inr p =>
        cases p with
        | head => exact Or.inl (List.Mem.head _)
        | tail _ t => exact Or.inr t
    · intro h
      apply (ih (x :: ys)).mpr
      cases h with
      | inr p => exact Or.inr (List.Mem.tail _ p)
      | inl p =>
        cases p with
        | head => exact Or.inr (List.Mem.head _)
        | tail _ t => exact Or.inl t

theorem reverseLists {α : Type} (i : α) (xs : List α) : i ∈ xs.reverse ↔ i ∈ xs := by
  constructor
  · intro h
    cases (revMember i xs []).mp h with
    | inl t => exact t
    | inr t => cases t
  · intro h; exact (revMember i xs []).mpr (Or.inl h)

theorem pairTruth (v : Env) (i j k : Fin n) (g : CNF n) :
    Accept ([⟨i,false⟩,⟨j,true⟩,⟨k,true⟩] :: [⟨i,false⟩,⟨j,true⟩,⟨k,false⟩] :: g) v ↔
    ((!v i.val || v j.val) = true ∧ Accept g v) := by
  unfold Accept
  rw [eval,eval]
  repeat rw [clauseEval]
  dsimp
  cases v i.val <;> cases v j.val <;> cases v k.val <;> cases eval v g <;> decide

def vals (v : Env) (gs : Group n) := gs.map (fun i => v i.val)

theorem circleChain (v : Env) (a b last wrap : Fin n) (xs : Group n) :
    Accept (circle a b (xs ++ [last,wrap])) v ↔
    Emit.chain (v a.val) (vals v (b :: xs)) (v last.val) := by
  induction xs generalizing a b with
  | nil =>
    have h := pairTruth v a b last (circle b last [wrap])
    have q := pairTruth v b last wrap []
    exact ⟨fun p => ⟨(h.mp p).left,(q.mp (h.mp p).right).left⟩,
      fun p => h.mpr ⟨p.left,q.mpr ⟨p.right,rfl⟩⟩⟩
  | cons c cs ih =>
    have h := pairTruth v a b c (circle b c (cs ++ [last,wrap]))
    exact ⟨fun p => ⟨(h.mp p).left,(ih b c).mp (h.mp p).right⟩,
      fun p => h.mpr ⟨p.left,(ih b c).mpr p.right⟩⟩

theorem valMember (v : Env) (i : Fin n) (xs : Group n) (h : i ∈ xs) :
    v i.val ∈ vals v xs := by
  induction h with
  | head => exact List.Mem.head _
  | tail _ _ ih => exact List.Mem.tail _ ih

theorem constantChain (v : Env) (b : Bool) (xs : Group n)
    (h : ∀ i, i ∈ xs → v i.val = b) : Emit.chain b (vals v xs) b := by
  induction xs with
  | nil => cases b <;> exact rfl
  | cons x xs ih =>
    have eq := h x (List.Mem.head _)
    have t := ih (fun i hi => h i (List.Mem.tail _ hi))
    have r : (!b || v x.val) = true := by rw [eq]; cases b <;> rfl
    exact ⟨r,eq.symm ▸ t⟩

theorem closedChain (v : Env) (a : Fin n) (xs : Group n) :
    Emit.chain (v a.val) (vals v xs) (v a.val) ↔ uniform v (a :: xs) := by
  constructor
  · intro h
    have eq : ∀ i, i ∈ a :: xs → v i.val = v a.val := by
      intro i hi
      cases hi with
      | head => rfl
      | tail _ t => exact Emit.cycleEquality _ _ h _ (valMember v i xs t)
    exact fun i hi j hj => (eq i hi).trans (eq j hj).symm
  · intro h
    exact constantChain v _ xs (fun i hi => h i (List.Mem.tail _ hi) a (List.Mem.head _))

theorem internalExact (v : Env) (xs : Group n) :
    Accept (internal xs) v ↔ uniform v xs := by
  have rev : uniform v xs.reverse ↔ uniform v xs :=
    ⟨fun h i hi j hj => h i ((reverseLists i xs).mpr hi) j ((reverseLists j xs).mpr hj),
     fun h i hi j hj => h i ((reverseLists i xs).mp hi) j ((reverseLists j xs).mp hj)⟩
  apply Iff.trans _ rev
  unfold internal
  cases xs.reverse with
  | nil =>
    constructor
    · intro _ i hi; cases hi
    · intro _; rfl
  | cons a ys =>
    cases ys with
    | nil =>
      constructor
      · intro _ i hi j hj
        cases hi with
        | tail _ t => cases t
        | head =>
          cases hj with
          | tail _ t => cases t
          | head => rfl
      · intro _; rfl
    | cons b zs => exact (circleChain v a b a b zs).trans (closedChain v a (b :: zs))

#print axioms revMember
#print axioms reverseLists
#print axioms pairTruth
#print axioms circleChain
#print axioms valMember
#print axioms constantChain
#print axioms closedChain
#print axioms internalExact
end SatReview.Gen

