import MachineBranch
namespace SatReview.Gen.Hist.VM
open Names
-- Only logical flips consume a meaningful bit. Unused suffixes count normally.
inductive Solves (P : Listing) : Config → Nat → Nat → Event → Prop where
  | halt {p t : Nat} {xs : Bank} {f : Event} {v : Bool}
      (h : At P p (.halt v)) (e : ∀ b : Bits, b.length = t → f b = v) :
      Solves P ⟨p,xs⟩ 1 t f
  | lead {s u : Config} {n k t : Nat} {f : Event} :
      Route P s n u → Solves P u k t f → Solves P s (n+k) t f
  | branch {p z o k t : Nat} {xs : Bank} {f : Event}
      (h : At P p (.flip z o))
      (a : ∀ v : Bool, Solves P ⟨if v then o else z,xs⟩ k t (fun b => f (v::b))) :
      Solves P ⟨p,xs⟩ (k+1) (t+1) f
  | weaken {s : Config} {n k t : Nat} {f : Event} :
      Solves P s n t f → n ≤ k → Solves P s k t f

theorem ratePos (D : Nat) : 1 ≤ rate D := Nat.le_trans (Nat.le_succ (D+1) |> Nat.le_trans (Nat.zero_lt_succ D)) (Nat.le_add_right _ _)

theorem compileLaw {P : Listing} {s : Config} {n t D : Nat} {f : Event}
    (k : Nat) (a : Solves P s n t f) (h : fits D s n) :
    Law (compile k P) (physical k P s) (rate D*n) t f := by
  induction a with
  | @halt p t xs f v l e =>
    rw [Nat.mul_one]
    exact lawGrow (haltLaw (s:=physical k P ⟨p,xs⟩)
      (linked k l 0 (.stop v) rfl) e) (ratePos D)
  | lead r _ ih =>
    have u := fitsParts h
    cases routePath k r u.left with
    | intro d v =>
      have w := ih (Nat.le_trans (Nat.add_le_add_right (routeSize r) _) u.right)
      rw [Nat.mul_add]
      exact lawGrow (lawPath v.right w) (Nat.add_le_add_right v.left _)
  | @branch p z o n t xs f l _ ih =>
    have e : Fetch (compile k P) (physical k P ⟨p,xs⟩).pc
        (.toss (address k P z) (address k P o)) := linked k l 0 _ rfl
    rw [Nat.mul_succ]
    apply lawGrow _ (Nat.add_le_add_left (ratePos D) (rate D*n))
    apply flipLaw e
    intro v
    have b := ih v (fitsParts h).left
    cases v <;> exact b
  | weaken _ l ih =>
    have v := ih (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 l) _) h)
    exact lawGrow v (Nat.mul_le_mul_left _ l)
#print axioms ratePos
#print axioms compileLaw
end SatReview.Gen.Hist.VM
