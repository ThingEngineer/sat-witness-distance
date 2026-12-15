import SimpleBins
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {A : Type}

def trueTriples (g : CNF n) := ∀ c, c ∈ g → Triple c

theorem trueAppend {g f : CNF n} (h : trueTriples g) (k : trueTriples f) : trueTriples (g ++ f) := by
  intro c l
  cases (onEither c g f).mp l with
  | inl p => exact h c p
  | inr p => exact k c p

theorem trueCons {g : CNF n} {x y z : Lit n} (a : x.idx ≠ y.idx)
    (b : x.idx ≠ z.idx) (c : y.idx ≠ z.idx) (h : trueTriples g) :
    trueTriples ([x,y,z]::g) := by
  intro r l
  cases l with
  | head => exact ⟨x,y,z,rfl,a,b,c⟩
  | tail _ p => exact h r p

theorem neighbor3 {a b c : A} {xs : List A} (h : simpleList (a::b::c::xs)) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  exact ⟨fun e => h.left (by rw [e]; exact List.Mem.head _),
    fun e => h.left (by rw [e]; exact List.Mem.tail _ (List.Mem.head _)),
    fun e => h.right.left (by rw [e]; exact List.Mem.head _)⟩

theorem cycleStep {a b c : Fin n} {xs : Group n} (t : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (h : trueTriples (circle b c xs)) : trueTriples (circle a b (c::xs)) := by
  rw [circle]
  apply trueCons
  · exact t.left
  · exact t.right.left
  · exact t.right.right
  apply trueCons
  · exact t.left
  · exact t.right.left
  · exact t.right.right
  exact h

theorem cycleBody (a b : Fin n) (xs : Group n) (h : simpleList (a::b::xs)) :
    trueTriples (circle a b xs) := by
  induction xs generalizing a b with
  | nil => intro c hc; cases hc
  | cons c xs ih => exact cycleStep (neighbor3 h) (ih b c h.right)

theorem rotateSimple {x : A} {xs : List A} (h : simpleList (x::xs)) :
    simpleList (xs ++ [x]) := by
  induction xs with
  | nil => exact ⟨(fun a => by cases a),True.intro⟩
  | cons y ys ih =>
    rw [List.cons_append]
    refine ⟨?_,ih ⟨fun a => h.left (List.Mem.tail _ a),h.right.right⟩⟩
    intro v
    cases (onEither y ys [x]).mp v with
    | inl a => exact h.right.left a
    | inr a =>
      cases a with
      | head => exact h.left (List.Mem.head _)
      | tail _ e => cases e

theorem rotateTwice {x y : A} {xs : List A} (h : simpleList (x::y::xs)) :
    simpleList (xs ++ [x,y]) := by
  have e : (xs ++ [x]) ++ [y] = xs ++ [x,y] := by
    clear h
    induction xs with
    | nil => rfl
    | cons a as ih =>
      rw [List.cons_append,List.cons_append,List.cons_append,ih]
  rw [← e]
  exact rotateSimple (x := y) (xs := xs ++ [x]) (rotateSimple h)

theorem cycleActual (xs : Group n) (s : simpleList xs) (l : 4 ≤ xs.length) :
    trueTriples (internal xs) := by
  have v : simpleList xs.reverse :=
    simpleReverse xs [] s True.intro (fun _ _ h => by cases h)
  have len : xs.reverse.length = xs.length := flippedLength xs []
  rw [← len] at l
  unfold internal
  cases e : xs.reverse with
  | nil => rw [e] at l; cases l
  | cons a ys =>
    rw [e] at v l
    cases ys with
    | nil => exact False.elim (Nat.not_le_of_gt (show 1 < 4 from by decide) l)
    | cons b zs =>
      cases zs with
      | nil => exact False.elim (Nat.not_le_of_gt (by decide : 2 < 4) l)
      | cons c ts =>
        cases ts with
        | nil => exact False.elim (Nat.not_le_of_gt (by decide : 3 < 4) l)
        | cons f fs =>
          exact cycleStep (neighbor3 v) (cycleStep (neighbor3 v.right)
            (cycleBody c f (fs ++ [a,b]) (rotateTwice v)))
#print axioms trueAppend
#print axioms trueCons
#print axioms neighbor3
#print axioms cycleStep
#print axioms cycleBody
#print axioms rotateSimple
#print axioms rotateTwice
#print axioms cycleActual
end SatReview.Gen.Hist
