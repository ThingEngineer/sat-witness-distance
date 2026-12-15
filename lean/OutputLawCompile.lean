import OutputLawTree
namespace SatReview.Gen.Hist.VM.OutputLaw
open Names Iso Aff
theorem compileTree {P : Listing} {s : Config} {n t D : Nat} {f : Response}
    (k : Nat) (a : Tree P s n t f) (h : fits D s n) :
    OutputLaw.Law (Aff.returned k P) (physical k P s) (rate D*n+extra D) t f := by
  induction a with
  | done e =>
    rw [Nat.mul_zero,Nat.zero_add]
    exact last k h e
  | lead r _ ih =>
    have u := fitsParts h
    cases routePath k r u.left with
    | intro d v =>
      have w := ih (Nat.le_trans (Nat.add_le_add_right (routeSize r) _) u.right)
      rw [Nat.mul_add,Nat.add_assoc]
      exact grow (lead (pathExtend v.right _) w) (Nat.add_le_add_right v.left _)
  | @branch p z o n t xs f l _ ih =>
    have e : Fetch (Aff.returned k P) (physical k P ⟨p,xs⟩).pc
        (.toss (address k P z) (address k P o)) := getLeft _ _ _ _ (linked k l 0 _ rfl)
    rw [Nat.mul_succ,Nat.add_right_comm _ (rate D)]
    apply grow _ (Nat.add_le_add_left (ratePos D) _)
    apply OutputLaw.flip e
    intro v
    have b := ih v (fitsParts h).left
    cases v <;> exact b
  | weaken _ l ih =>
    have v := ih (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 l) _) h)
    exact grow v (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _)

theorem machine {P : Listing} {k t : Nat} {d : Clock} {x : Bits} {f : Response}
    (h : Tree P (initial k x) (d.bound x.length) t f) :
    OutputLaw.Law (transducer P k d).code ⟨0,x,[]⟩ (fuel (transducer P k d) x) t f := by
  let D := ceiling k x.length (d.bound x.length)
  have a := compileTree (D:=D) k h (Nat.le_refl _)
  have b := lead (pathExtend (atStart k P x) _) a
  apply grow b
  rw [← Nat.add_assoc]
  unfold extra
  rw [← Nat.add_assoc]
  exact outputBound k d (s:=x.length) (Nat.le_refl _) (Nat.le_refl _)
#print axioms compileTree
#print axioms machine
end SatReview.Gen.Hist.VM.OutputLaw
