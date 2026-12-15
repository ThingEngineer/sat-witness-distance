import UniqueExtension
namespace SatReview.Gen.Hist.Iso
open Names
variable {n : Nat} {g : CNF n} {j : Nat} {b : Bits}
theorem liveIff (x : Nat) :
    live n j (indicator g) x b = 1 ↔ surviving g j b (asBit x) := by
  unfold live indicator passBit surviving Accept
  cases eval (asBit x) g <;> cases passes n j b (asBit x) <;> decide

theorem survivingIndex {a : Assignment} (h : surviving g j b a) :
    surviving g j b (asBit (indexOf n a)) :=
  ⟨onlyDeclared g _ _ (indexBits n a) h.left, (passLocal (indexBits n a) j b).symm.trans h.right⟩

theorem singletonCount (h : Unique (encode g j b)) : kept n j (indicator g) b = 1 := by
  have p : Has (encode g j b) := by
    cases h with
    | intro w u => exact ⟨w,u.left⟩
  cases p with
  | intro w u =>
    let x := indexOf n (extend _ w)
    have hx : x < 2^n := indexBound _ _
    have a : surviving g j b (asBit x) := survivingIndex ((encodeFiber g j b).sound _ u)
    have e (i : Nat) (l : i < 2^n) : live n j (indicator g) i b = hit i x := by
      cases decEq x i with
      | isTrue q => rw [← q,yesHit]; exact (liveIff x).mpr a
      | isFalse q =>
        rw [noHit i x q]
        have z : live n j (indicator g) i b ≠ 1 :=
          fun c => q (indicesUnique h hx l a ((liveIff i).mp c))
        have binary (p r : Bool) : bit p * bit r ≠ 1 → bit p * bit r = 0 := by
          cases p <;> cases r <;> decide
        exact binary _ _ z
    unfold kept
    rw [sumCongr _ _ _ e,hitSum,if_pos hx]

theorem exactIsolation (g : CNF n) (j : Nat) (b : Bits) :
    isolated n j (indicator g) b = true ↔ Unique (encode g j b) := by
  refine ⟨uniqueEncoding,?_⟩
  intro h
  rw [isolated,singletonCount h]
  rfl

theorem isolationProbability (g : CNF n) (s : Has g) :
    ∃ j, 0 < j ∧ j ≤ n+1 ∧ AtLeast 1 8 (hashBits n j) (fun b => Unique (encode g j b)) := by
  cases sourceLevel s with
  | intro j u =>
    have t := tallyBits (isolated n j (indicator g)) (hashBits n j)
    refine ⟨j,u.left,u.right.left,_,tallyTransport _ _ _ (fun b _ => exactIsolation g j b) _ t,?_⟩
    rw [Nat.one_mul]
    exact u.right.right
#print axioms liveIff
#print axioms survivingIndex
#print axioms singletonCount
#print axioms exactIsolation
#print axioms isolationProbability
end SatReview.Gen.Hist.Iso
