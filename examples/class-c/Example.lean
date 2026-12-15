import Definitions
open SatReview
namespace Small
def x : Fin 3 := ⟨0,by decide⟩
def y : Fin 3 := ⟨1,by decide⟩
def z : Fin 3 := ⟨2,by decide⟩
def row (a b c : Bool) : Clause 3 := [⟨x,a⟩,⟨y,b⟩,⟨z,c⟩]
-- Each row forbids the complement of its three signs.
def g : CNF 3 := [row true true true, row true true false,
  row true false true, row true false false, row false true true,
  row false true false, row false false true]

theorem split {n : Nat} (P : Fin (n+1) → Prop)
    (h : P ⟨0,Nat.zero_lt_succ _⟩)
    (t : ∀ i : Fin n, P ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩) : ∀ i, P i := by
  intro i
  cases i with
  | mk v b =>
    cases v with
    | zero => exact h
    | succ k => exact t ⟨k,Nat.lt_of_succ_lt_succ b⟩

theorem three {P : Fin 3 → Prop} (a : P x) (b : P y) (c : P z) : ∀ i, P i :=
  split P a (split _ b (split _ c (fun i => Fin.elim0 i)))

theorem seven {P : Fin g.length → Prop}
    (a : P ⟨0,by decide⟩) (b : P ⟨1,by decide⟩) (c : P ⟨2,by decide⟩)
    (d : P ⟨3,by decide⟩) (e : P ⟨4,by decide⟩) (f : P ⟨5,by decide⟩)
    (h : P ⟨6,by decide⟩) : ∀ i, P i := by
  exact split (n:=6) P a (split _ b (split _ c (split _ d (split _ e (split _ f
    (split _ h (fun i => Fin.elim0 i)))))))

theorem rowTriple (a b c : Bool) : Triple (row a b c) :=
  ⟨⟨x,a⟩,⟨y,b⟩,⟨z,c⟩,rfl,(by decide : x ≠ y),(by decide : x ≠ z),(by decide : y ≠ z)⟩

theorem allTriples : ∀ c, c ∈ g → Triple c := by
  intro c h
  unfold g at h
  cases h with
  | head => exact rowTriple _ _ _
  | tail _ h =>
    cases h with
    | head => exact rowTriple _ _ _
    | tail _ h =>
      cases h with
      | head => exact rowTriple _ _ _
      | tail _ h =>
        cases h with
        | head => exact rowTriple _ _ _
        | tail _ h =>
          cases h with
          | head => exact rowTriple _ _ _
          | tail _ h =>
            cases h with
            | head => exact rowTriple _ _ _
            | tail _ h =>
              cases h with
              | head => exact rowTriple _ _ _
              | tail _ h =>
                cases h

theorem usesAll : ∀ i, ∀ j : Fin g.length, Uses i (g.get j) := by
  apply three
  · apply seven <;> exact ⟨_,List.Mem.head _,rfl⟩
  · apply seven <;> exact ⟨_,List.Mem.tail _ (List.Mem.head _),rfl⟩
  · apply seven <;> exact ⟨_,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),rfl⟩

theorem eqSigns {a b c d e f : Bool} (h : SameSigned (row a b c) (row d e f)) :
    a = d ∧ b = e ∧ c = f := by
  have i := (h ⟨x,a⟩).mp (List.Mem.head _)
  have j := (h ⟨y,b⟩).mp (List.Mem.tail _ (List.Mem.head _))
  have k := (h ⟨z,c⟩).mp (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  unfold row at i j k
  constructor
  · cases i with
    | head => rfl
    | tail _ t => cases t with
      | tail _ t => cases t with
        | tail _ t => cases t
  constructor
  · cases j with
    | tail _ t => cases t with
      | head => rfl
      | tail _ t => cases t with
        | tail _ t => cases t
  · cases k with
    | tail _ t => cases t with
      | tail _ t => cases t with
        | head => rfl
        | tail _ t => cases t

theorem distinct : ∀ i j : Fin g.length, SameSigned (g.get i) (g.get j) → i=j := by
  apply seven <;> apply seven <;> intro h
  all_goals first | rfl | (have e := eqSigns h; cases e.left <;> cases e.right.left <;> cases e.right.right)

theorem connectedAt (d : Option (Fin 3)) (s : Fin 3) (hs : d ≠ some s) :
    Connected g d := by
  let k : Fin g.length := ⟨0,by decide⟩
  intro a b ha hb
  have u : Walk g d a (.inr k) := by
    cases a with
    | inl i => exact Walk.step (Walk.start ha) (usesAll i k) True.intro
    | inr j => exact Walk.step (Walk.step (Walk.start ha) (z:=.inl s)
        (usesAll s j) hs) (usesAll s k) True.intro
  cases b with
  | inl i => exact Walk.step u (usesAll i k) hb
  | inr j => exact Walk.step (Walk.step u (z:=.inl s) (usesAll s k) hs) (usesAll s j) hb

theorem member : ClassC g := by
  refine ⟨⟨1,rfl⟩,allTriples,distinct,?_,?_,connectedAt none x (by decide),?_⟩
  · apply three
    · intro b
      cases b
      · exact ⟨_,List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),List.Mem.head _⟩
      · exact ⟨_,List.Mem.head _,List.Mem.head _⟩
    · intro b
      cases b
      · exact ⟨_,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),List.Mem.tail _ (List.Mem.head _)⟩
      · exact ⟨_,List.Mem.head _,List.Mem.tail _ (List.Mem.head _)⟩
    · intro b
      cases b
      · exact ⟨_,List.Mem.tail _ (List.Mem.head _),List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
      · exact ⟨_,List.Mem.head _,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
  · apply three <;> decide
  · apply three
    · exact connectedAt _ y (by decide)
    · exact connectedAt _ z (by decide)
    · exact connectedAt _ x (by decide)

def key : Word 3 := fun _ => true
def guess : Word 3 := fun i => !(i.val == 2)
theorem only : Unique g := by
  refine ⟨key,rfl,?_⟩
  intro w hw
  have a : Sat g (fun i => if i.val == 0 then w x else if i.val == 1 then w y else w z) := hw
  apply three <;> cases hx : w x <;> cases hy : w y <;> cases hz : w z <;>
    rw [hx,hy,hz] at a <;> cases a <;> rfl

theorem distanceOne : ham guess key = 1 := rfl
theorem guessWorks : Close Half g guess := ⟨key,rfl,(by decide : 1+1 ≤ 3)⟩
theorem guessFails : ¬ Sat g guess := by intro bad; cases bad
#print axioms member
#print axioms only
#print axioms distanceOne
#print axioms guessWorks
#print axioms guessFails
end Small
