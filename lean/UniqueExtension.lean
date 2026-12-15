import RandomizedIsolation
namespace SatReview.Gen.Hist.Iso
open Names
variable {n : Nat} {g : CNF n} {j : Nat} {b : Bits}
theorem oneExtension (a : Assignment) :
    surviving g j b a ↔
    ∃ v, Sat (encode g j b) v ∧ agree n a (extend _ v) ∧
      ∀ w, Sat (encode g j b) w → agree n a (extend _ w) → ∀ i, v i = w i := by
  have f := encodeFiber g j b
  constructor
  · intro h
    cases f.lift a h with
    | intro c u =>
      have s := (finiteSat _ _).mpr u.left
      have z : agree n a (extend _ (restrict (vars n j) c)) := by
        intro i l
        rw [extend,dif_pos (Nat.lt_of_lt_of_le l f.within)]
        exact u.right _ l
      refine ⟨_,s,z,?_⟩
      intro w r t i
      have v := f.single _ _ u.left r (fun k l => (u.right k l).symm.trans (t k l))
      have e : extend _ w i.val = w i := by unfold extend; rw [dif_pos i.isLt]
      exact (v i.val i.isLt).trans e
  · intro h
    cases h with
    | intro v hv =>
      have u := f.sound _ hv.left
      exact ⟨onlyDeclared _ _ _ (fun i l => (hv.right.left i l).symm) u.left,
        (passLocal hv.right.left j b).trans u.right⟩

theorem indicesUnique (h : Unique (encode g j b)) {x y : Nat}
    (u : x < 2^n) (v : y < 2^n)
    (r : surviving g j b (asBit x)) (s : surviving g j b (asBit y)) : x = y := by
  cases h with
  | intro w hw =>
    cases (encodeFiber g j b).lift _ r with
    | intro a ha =>
      cases (encodeFiber g j b).lift _ s with
      | intro c hc =>
        have e := hw.right _ ((finiteSat _ _).mpr ha.left)
        have f := hw.right _ ((finiteSat _ _).mpr hc.left)
        apply digitsInject x y n
        · intro i l
          let k : Fin (vars n j) := ⟨i,Nat.lt_of_lt_of_le l (grows _ _)⟩
          exact (ha.right i l).trans (((e k).symm.trans (f k)).trans (hc.right i l).symm)
        · rw [shiftSmall _ _ u,shiftSmall _ _ v]
#print axioms oneExtension
#print axioms indicesUnique
end SatReview.Gen.Hist.Iso
