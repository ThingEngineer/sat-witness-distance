import OwnerLinks
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {d : Option (Fin n)} {P : Fin n → Prop} {K : Fin n → Nat}

theorem livingCopy (d : Option (Fin n)) (a b c x y z : Fin n)
    (r : Nat) (ha : a.val < r) (hb : b.val < r) (hc : c.val < r)
    (hx : r ≤ x.val) (hy : r ≤ y.val) (hz : r ≤ z.val) :
    (present d a ∧ present d b ∧ present d c) ∨
    (present d x ∧ present d y ∧ present d z) := by
  cases d with
  | none => exact Or.inl ⟨(fun h => by cases h),(fun h => by cases h),(fun h => by cases h)⟩
  | some i =>
    cases Nat.lt_or_ge i.val r with
    | inl lt =>
      have h : ∀ j : Fin n, r ≤ j.val → present (some i) j := by
        intro j e q
        rw [← Option.some.inj q] at e
        exact Nat.not_le_of_gt lt e
      exact Or.inr ⟨h x hx,h y hy,h z hz⟩
    | inr le =>
      have h : ∀ j : Fin n, j.val < r → present (some i) j := by
        intro j e q
        rw [← Option.some.inj q] at e
        exact Nat.not_le_of_gt e le
      exact Or.inl ⟨h a ha,h b hb,h c hc⟩

def aligned (K : Fin n → Nat) (j : Nat) (xs : Bus) :=
  ∀ i, ∀ h : j+i < n, K ⟨j+i,h⟩ = key (xs.getD i R)

theorem nextSix {j : Nat} {r : Row} {rs : Rows} {tail : Bus}
    (s : aligned K j (slots (r::rs) tail)) :
    aligned K (j+6) (slots rs tail) := by
  intro i h
  have e : j+(i+6) = j+6+i := by rw [Nat.add_comm i 6,Nat.add_assoc]
  have p := s (i+6) (by rw [e]; exact h)
  have l : key ((slots (r::rs) tail).getD (i+6) R) = key ((slots rs tail).getD i R) := rfl
  exact (congrArg K (indexEq ⟨j+6+i,h⟩ ⟨j+(i+6),by rw [e]; exact h⟩ e.symm)).trans (p.trans l)

theorem rowGround {k : Nat} {rs : Rows} {j : Nat} {tail : Bus}
    (s : aligned K j (slots rs tail)) {h : j + 6*rs.length ≤ n}
    (t : shaped d P (external n rs j h)) (u : ∃ r, r ∈ rs ∧ contact k r) :
    grounded K d P k := by
  induction rs generalizing j with
  | nil =>
    cases u with
    | intro _ z => cases z.left
  | cons r rs ih =>
    cases u with
    | intro q l =>
      have step : j+6 + 6*rs.length ≤ n := by
        rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 6,← Nat.add_assoc] at h
        exact h
      cases l.left with
      | tail _ later =>
        exact ih (nextSix s) (h := step)
          (t.sub (fun _ e => List.Mem.tail _ (List.Mem.tail _ e))) ⟨q,later,l.right⟩
      | head =>
        have a6 := Nat.le_trans (Nat.le_add_right (j+6) _) step
        have a5 := Nat.le_of_succ_le a6
        have a4 := Nat.le_of_succ_le a5
        have a3 := Nat.le_of_succ_le a4
        have a2 := Nat.le_of_succ_le a3
        have a1 := Nat.le_of_succ_le a2
        have left := clauseLinks t (List.Mem.head _)
        have right := clauseLinks t (List.Mem.tail _ (List.Mem.head _))
        cases livingCopy d ⟨j,a1⟩ ⟨j+1,a2⟩ ⟨j+2,a3⟩ ⟨j+3,a4⟩ ⟨j+4,a5⟩ ⟨j+5,a6⟩
            (j+3) (Nat.le_add_right (j+1) 2) (Nat.le_succ _) (Nat.le_refl _)
            (Nat.le_refl _) (Nat.le_succ _) (Nat.le_add_right (j+3) 2) with
        | inl p => exact oneCopy left (s 0 a1) (s 1 a2) (s 2 a3) p.left p.right.left p.right.right l.right
        | inr p => exact oneCopy right (s 3 a4) (s 4 a5) (s 5 a6) p.left p.right.left p.right.right l.right
#print axioms livingCopy
#print axioms nextSix
#print axioms rowGround
end SatReview.Gen.Hist
