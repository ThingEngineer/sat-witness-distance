import CircleBridge
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {d : Option (Fin n)} {P : Fin n → Prop}

theorem chainLinks (a b c : Fin n) (xs : Group n)
    (e : shaped d P (circle a b (c::xs))) : linked d P (a::b::c::xs) := by
  induction xs generalizing a b c with
  | nil => exact clauseLinks e (List.Mem.head _)
  | cons x xs ih =>
    have t : ([⟨a,false⟩,⟨b,true⟩,⟨c,true⟩] : Clause n) ∈ circle a b (c::x::xs) := List.Mem.head _
    exact extendLinks (clauseLinks e t)
      (ih b c x (e.sub (fun _ h => List.Mem.tail _ (List.Mem.tail _ h))))
      (tripleFront (e.left _ t)).right.right

theorem wrappedLinks (a b : Fin n) (xs : Group n)
    (e : shaped d P (circle a b (xs ++ [a,b]))) : linked d P (a::b::xs) := by
  have u : linked d P (a::b::(xs ++ [a,b])) := by
    cases xs with
    | nil => exact chainLinks a b a [b] e
    | cons c ys => exact chainLinks a b c (ys ++ [a,b]) e
  have v : inside (a::b::xs) (a::b::(xs ++ [a,b])) :=
    fun i hi => (onEither i (a::b::xs) [a,b]).mpr (Or.inl hi)
  exact fun i hi j hj => u i (v i hi) j (v j hj)

theorem linkedCycle (xs : Group n) (e : shaped d P (internal xs)) : linked d P xs := by
  have h : linked d P xs.reverse := by
    unfold internal at e
    cases w : xs.reverse with
    | nil => intro i hi; cases hi
    | cons a ys =>
      cases ys with
      | nil =>
        intro i hi j hj
        cases hi with
        | tail _ p => cases p
        | head =>
          cases hj with
          | tail _ p => cases p
          | head => exact fun _ _ => Iff.rfl
      | cons b ys => rw [w] at e; exact wrappedLinks a b ys e
  intro i hi j hj
  exact h i ((reverseLists i xs).mpr hi) j ((reverseLists j xs).mpr hj)

theorem extractBucket (a : Bins n) (j : Nat) (h : j < a.size) :
    bucket a j ∈ a.toList := by
  rw [collectList]
  have v : ∀ k (hk : k ≤ a.size) (xs : List (Group n)),
      j < k ∨ bucket a j ∈ xs → bucket a j ∈ collect a k hk xs := by
    intro k
    induction k with
    | zero =>
      intro _ xs t
      cases t with
      | inl l => exact False.elim (Nat.not_lt_zero _ l)
      | inr l => exact l
    | succ k ih =>
      intro hk xs t
      apply ih (Nat.le_of_succ_le hk) (a.get ⟨k,hk⟩::xs)
      cases t with
      | inr l => exact Or.inr (List.Mem.tail _ l)
      | inl l =>
        cases Nat.lt_or_ge j k with
        | inl p => exact Or.inl p
        | inr p =>
          have eq := Nat.le_antisymm (Nat.le_of_lt_succ l) p
          cases eq
          rw [bucket,getAt a.data j hk]
          exact Or.inr (List.Mem.head _)
  exact v _ _ _ (Or.inl h)

theorem partCycle (xs : Group n) (gs : List (Group n)) (t : xs ∈ gs) :
    inside (internal xs) (gs.map internal).join := by
  induction gs with
  | nil => cases t
  | cons g gs ih =>
    intro c hc
    rw [List.map,List.join]
    apply (onEither _ _ _).mpr
    cases t with
    | head => exact Or.inl hc
    | tail _ l => exact Or.inr (ih l c hc)
#print axioms chainLinks
#print axioms wrappedLinks
#print axioms linkedCycle
#print axioms extractBucket
#print axioms partCycle
end SatReview.Gen.Hist
