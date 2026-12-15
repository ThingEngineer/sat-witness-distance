import OneHot
namespace SatReview.Gen

theorem maskBounds (xs : Signals) (f : Nat → Bool) (k i : Nat)
    (h : early xs i) (pos : 0 < i) :
    early (masked xs f k) i ∧ (masked xs f k).length = xs.length := by
  induction xs generalizing k with
  | nil => exact ⟨h,rfl⟩
  | cons x xs ih =>
    have t := ih (k+1) (fun y hy => h y (List.Mem.tail _ hy))
    rw [maskedCons]
    refine ⟨?_,congrArg Nat.succ t.right⟩
    intro y hy
    cases hy with
    | head =>
      cases f k with
      | false => exact pos
      | true => exact h x (List.Mem.head _)
    | tail _ ht => exact t.left y ht

theorem columnLayer (r : Nat) (xs : Signals) (digits : Nat → Nat) (j i : Nat)
    (pos : 0 < i) (h : early xs i) (len : xs.length = 2^r) :
    let p := column r xs digits j i
    Layer false i (masked xs (fun t => digit (digits t) j) 0) p.next [p.value] p.rows := by
  have q := maskBounds xs (fun t => digit (digits t) j) 0 i h pos
  exact treeLaw false r _ i pos q.left (q.right.trans len)

theorem maskSmall (a : Env) (xs : Signals) (t : Nat) (f : Nat → Bool) (p : hot a xs t) :
    mass a (masked xs f 0) ≤ 1 := by
  rw [maskedBit a xs f 0 t p]
  cases f (0+t) <;> decide

theorem columnBit (r : Nat) (xs : Signals) (digits : Nat → Nat) (j i : Nat)
    (pos : 0 < i) (h : early xs i) (len : xs.length = 2^r)
    (a : Env) (t : Nat) (p : hot a xs t) (ok : valid a (column r xs digits j i).rows) :
    active a (column r xs digits j i).value = digit (digits t) j := by
  have q := columnLayer r xs digits j i pos h len
  have b := q.balance a ok (Or.inr (maskSmall a xs t _ p))
  rw [mass,mass,Nat.add_zero,maskedBit a xs _ 0 t p,Nat.zero_add] at b
  cases e : active a (column r xs digits j i).value <;>
    cases u : digit (digits t) j <;> rw [e,u] at b <;> first | rfl | cases b

structure Columns (xs : Signals) (digits : Nat → Nat) (js : List Nat)
    (i : Nat) (p : Batch Signals 0) : Prop where
  grows : i ≤ p.next
  ends : early p.value p.next
  stable : ∀ a b, valid a p.rows → preserve a b p.next → valid b p.rows
  unique : ∀ a b, valid a p.rows → valid b p.rows → preserve a b i → preserve a b p.next
  extend : ∀ a, mass a xs = 1 → ∃ b, preserve a b i ∧ valid b p.rows
  result : ∀ a t, hot a xs t → valid a p.rows →
    p.value.map (active a) = js.map (digit (digits t))

theorem pairRows {α β : Type} (i : Nat) (p : Build α 0) (f : Build (List β) 0)
    (g : α → List β → List β) (a : Env) :
    valid a (seqB p (fun x => seqB f (fun ys => done (g x ys))) i).rows ↔
    valid a (p i).rows ∧ valid a (f (p i).next).rows := by
  have u := joinValid a (p i).rows ((f (p i).next).rows ++ [])
  have v := joinValid a (f (p i).next).rows []
  exact ⟨fun h => ⟨(u.mp h).left,(v.mp (u.mp h).right).left⟩,
    fun h => u.mpr ⟨h.left,v.mpr ⟨h.right,True.intro⟩⟩⟩

theorem allColumns (r : Nat) (xs : Signals) (digits : Nat → Nat) (js : List Nat) (i : Nat)
    (pos : 0 < i) (h : early xs i) (len : xs.length = 2^r) :
    Columns xs digits js i (eachA (column r xs digits) js i) := by
  induction js generalizing i with
  | nil =>
    exact ⟨Nat.le_refl _,(by intro z hz; cases hz),fun _ _ _ _ => True.intro,
      fun _ _ _ _ e => e,fun a _ => ⟨a,fun _ _ => rfl,True.intro⟩,fun _ _ _ _ => rfl⟩
  | cons j js ih =>
    let c := column r xs digits
    let p := c j i
    let q := eachA c js p.next
    have u := columnLayer r xs digits j i pos h len
    have v := ih p.next (Nat.lt_of_lt_of_le pos u.grows) (earlier xs h u.grows)
    have pack (a : Env) : valid a (eachA c (j :: js) i).rows ↔ valid a p.rows ∧ valid a q.rows :=
      pairRows i (c j) (eachA c js) List.cons a
    refine ⟨Nat.le_trans u.grows v.grows,?_,?_,?_,?_,?_⟩
    · have e : early (p.value :: q.value) q.next := by
        intro z hz
        cases hz with
        | head => exact Nat.lt_of_lt_of_le (u.ends _ (List.Mem.head _)) v.grows
        | tail _ t => exact v.ends _ t
      exact e
    · intro a b ha e
      have t := (pack a).mp ha
      exact (pack b).mpr ⟨u.stable a b t.left (keepTo e v.grows),v.stable a b t.right e⟩
    · intro a b ha hb e
      have ta := (pack a).mp ha
      have tb := (pack b).mp hb
      exact v.unique a b ta.right tb.right (u.unique a b ta.left tb.left e)
    · intro a one
      cases (massOne a xs).mp one with
      | intro t ht =>
        cases u.extend a (maskSmall a xs t _ ht) with
        | intro b hb =>
          cases v.extend b ((sameMass a b i xs pos h hb.left).trans one) with
          | intro d hd =>
            exact ⟨d,keepBoth hb.left (keepTo hd.left u.grows),
              (pack d).mpr ⟨u.stable b d hb.right hd.left,hd.right⟩⟩
    · intro a t ht ok
      have z := (pack a).mp ok
      have ec : active a p.value = digit (digits t) j :=
        columnBit r xs digits j i pos h len a t ht z.left
      have eq : q.value.map (active a) = js.map (digit (digits t)) := v.result a t ht z.right
      have e : active a p.value :: q.value.map (active a) =
          digit (digits t) j :: js.map (digit (digits t)) := by rw [ec,eq]
      exact e

#print axioms maskBounds
#print axioms columnLayer
#print axioms maskSmall
#print axioms columnBit
#print axioms pairRows
#print axioms allColumns
end SatReview.Gen

