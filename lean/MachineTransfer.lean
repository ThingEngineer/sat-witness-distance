import RuntimeClock
namespace SatReview.Gen.Hist.VM
open Names
variable {m : Program} {x : Bits} {t : Nat} {f : Event}

theorem machineCounts (a : Law m.code ⟨0,x,[]⟩ (fuel m x) t f) :
    tapes t * countYes (fuel m x) (fun b => (run m x b).fst) =
      tapes (fuel m x) * countYes t f := a.counts _ (Nat.le_refl _)

theorem transferRate (a : Law m.code ⟨0,x,[]⟩ (fuel m x) t f) {p d : Nat}
    (h : AtLeast p d t (fun b => f b = true)) :
    AtLeast p d (fuel m x) (accepts m x) := by
  cases h with
  | intro i u =>
    have e : i = countYes t f := tallyUnique _ _ _ _ u.left (tallyBits _ _)
    have w := u.right
    rw [e] at w
    let g := fun b => (run m x b).fst
    refine ⟨countYes (fuel m x) g,tallyBits g _,?_⟩
    have v := Nat.mul_le_mul_left (tapes (fuel m x)) w
    rw [rotateProduct _ p,rotateProduct (tapes (fuel m x)) d,← machineCounts a,
      Nat.mul_comm (tapes (fuel m x)) (tapes t),rotateProduct p,rotateProduct d] at v
    have z : 0 < tapes t := by rw [tapeCard]; exact powPos _
    exact Nat.le_of_mul_le_mul_left v z

theorem transferWitness (a : Law m.code ⟨0,x,[]⟩ (fuel m x) t f) {b : Bits}
    (h : accepts m x b) : ∃ l : Bits, l.length = t ∧ f l = true := by
  cases a.image _ (Nat.le_refl _) b with
  | intro l u => exact ⟨l,u.left,u.right.symm.trans h⟩

theorem compiledRP {L : Language} (P : Listing) (k : Nat) (b : Clock)
    (spec : ∀ x : Bits, ∃ t f, Solves P (initial k x) (b.bound x.length) t f ∧
      (L x → AtLeast 1 2 t (fun r => f r = true)) ∧
      (∀ r : Bits, r.length = t → f r = true → L x)) : InRP L := by
  refine ⟨machine P k b,?_⟩
  intro x
  cases spec x with
  | intro t u =>
    cases u with
    | intro g h =>
      have v := machineLaw b h.left
      refine ⟨fun l => transferRate v (h.right.left l),?_⟩
      intro a _ r
      cases transferWitness v r with
      | intro w z => exact h.right.right w z.left z.right
#print axioms machineCounts
#print axioms transferRate
#print axioms transferWitness
#print axioms compiledRP
end SatReview.Gen.Hist.VM
