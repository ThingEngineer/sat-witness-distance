import DirectNative
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
-- An exact hit criterion after projection, with no isolation or
-- uniqueness promise and no correctness hypothesis on m.
theorem survivorIff {n : Nat} (g : CNF n) (q : Chance) (m : Program) (j : Nat) (a b : Bits)
    (d : ¬ fitsAddress q (encode g (j+1) a)) :
    (∃ v, recoverOn q m g (j+1) a b = some v ∧ Sat g v) ↔
      ∃ u, surviving g (j+1) a u := by
  have e : Walsh.uniformWitness q m (vars n (j+1)) (encode g (j+1) a) b =
      Walsh.direct (encode g (j+1) a) := (directLaw q m (encode g (j+1) a) d).right.right.left b
  have f := encodeFiber g (j+1) a
  unfold recoverOn
  rw [e]
  constructor
  · intro h
    cases h with
    | intro v r =>
      have u := r.left
      cases i : Walsh.direct (encode g (j+1) a) with
      | none => rw [i] at u; cases u
      | some z => exact ⟨_,f.sound _ (Walsh.directSound _ _ i)⟩
  · intro h
    cases h with
    | intro u r =>
      cases f.lift u r with
      | intro z t =>
        have w : Has (encode g (j+1) a) := ⟨_,(finiteSat _ z).mpr t.left⟩
        cases Walsh.directComplete _ w with
        | intro v i =>
          have l := Walsh.directSound _ _ i
          rw [i]
          exact ⟨_,keepProjection l,project l⟩

theorem belowCutoff {n : Nat} (g : CNF n) (w : Width g) (q : Chance) (m : Program)
    (V : Listing) (k j : Nat) (a b z : Bits) (c : Clock)
    (l : j ≤ n) (h : a.length = hashBits n (j+1)) (t : b.length ≤ c.bound (putCNF g []).length)
    (small : vars n (j+1) < 367682125825) :
    let P := pipeline (Walsh.sideLength q) V
    let x := putCNF g []
    let v := recoverOn q m g (j+1) a z
    Route P (sliced 0 x a b j (zeros (k+5))) ((pipelineClock c (Walsh.sideLength q)).bound x.length)
      (trialReturn P (k+6) j x (asReply b v)) ∧
      ((∃ s, v = some s ∧ Sat g s) ↔ ∃ u, surviving g (j+1) a u) := by
  have d : ¬ fitsAddress q (encode g (j+1) a) :=
    fun e => Nat.not_le_of_gt small (minimumQuery g j a e)
  exact ⟨pipelineExact g w q m V k j a b z c l (Nat.le_of_eq h) t d,
    survivorIff g q m j a z d⟩
#print axioms survivorIff
#print axioms belowCutoff
end SatReview.Gen.Hist.VM.Direct
