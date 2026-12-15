import Six
namespace SatReview.Gen.Hist
open Names
variable {i j k : Nat} {S : Zone} {β : Type} [View β] {xs ys : Signals}

def term (x y : Aux) := majority x y root true

theorem termSix (pos : 0 < i) {x y : Aux}
    (a : InScope allNames i x) (b : InScope allNames i y) :
    Six i (i+1) (term x y i).rows [aux i] := by
  intro k h
  cases decEq i k with
  | isFalse no =>
    have e : uses k [aux i] = hit k i + 0 := rfl
    rw [e,noHit _ _ no] at h
    exact False.elim (h rfl)
  | isTrue eq =>
    cases eq
    refine ⟨Nat.le_refl _,Nat.lt_succ_self _,yesHit i,?_⟩
    let t := fun m n : Nat => hit i m + hit i n + hit i i
    have u : occ i (term x y i).rows =
        t x.id y.id + (t x.id y.id + (t x.id 0 + (t x.id 0 + (t y.id 0 + (t y.id 0 + 0))))) := rfl
    rw [u]
    dsimp only
    rw [noHit _ _ (Nat.ne_of_lt a.left),noHit _ _ (Nat.ne_of_lt b.left),
      noHit _ _ (Nat.ne_of_lt pos),yesHit]

theorem eachSix {p : Aux → Build β 0} {flat : β → Signals}
    {collect : List β → Signals} (empty : collect [] = [])
    (cons : ∀ b bs, collect (b :: bs) = flat b ++ collect bs)
    (a : InScope allNames i xs)
    (run : ∀ x, InScope allNames i x → ∀ j, i ≤ j → Run allNames j (p x))
    (miss : ∀ x, InScope allNames i x → ∀ j k, i ≤ k → k < j → Run (avoid k) j (p x))
    (six : ∀ x, InScope allNames i x → ∀ j, i ≤ j →
      Six j (p x j).next (p x j).rows (flat (p x j).value)) :
    Six i (eachA p xs i).next (eachA p xs i).rows (collect (eachA p xs i).value) := by
  have go (ls : Signals) (hl : InScope allNames i ls) (j : Nat) (ij : i ≤ j) :
      Six j (eachA p ls j).next (eachA p ls j).rows (collect (eachA p ls j).value) := by
    induction ls generalizing j with
    | nil =>
      have e : (eachA p [] j).value = [] := rfl
      rw [e,empty]
      exact sixNil _
    | cons x ls ih =>
      let u := p x j
      let v := eachA p ls u.next
      have r := run x hl.left j ij
      have iu := Nat.le_trans ij r.grows
      have t := eachRun (p:=p) (F:=sees (Under allNames i)) (xs:=ls) (i:=u.next) hl.right
        (fun y hy l e => run y hy l (Nat.le_trans iu e))
      have zero (k : Nat) (jk : j ≤ k) (ku : k < u.next) : occ k v.rows = 0 := by
        have m := eachRun (p:=p) (F:=sees (Under allNames i)) (xs:=ls) (i:=u.next) hl.right
          (fun y hy l e => miss y hy l k (Nat.le_trans ij jk) (Nat.lt_of_lt_of_le ku e))
        exact occFree m.rows (fun _ _ h => h.right)
      have z := sixJoin (six x hl.left j ij) (ih hl.right u.next iu) r.grows t.grows r.rows zero
      have f : (eachA p (x :: ls) j).value = u.value :: v.value := rfl
      rw [f,cons]
      intro k ne
      have e := z k ne
      have eq : (eachA p (x :: ls) j).rows = u.rows ++ (v.rows ++ []) := rfl
      refine ⟨e.left,e.right.left,e.right.right.left,?_⟩
      rw [eq,occJoin,occNil,← occJoin]
      exact e.right.right.right
  exact go xs a i (Nat.le_refl _)

#print axioms termSix
#print axioms eachSix
end SatReview.Gen.Hist
