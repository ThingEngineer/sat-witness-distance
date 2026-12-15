import KnowledgeList
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
theorem name (p : Nat × Aux) (w : Bits) : (lit p w).id = p.snd.id := by
  rw [lit]
  cases w.getD p.fst false <;> rfl
theorem actionPass (x : Aux) (w : Bits) (ps : List (Nat × Aux)) (i : Nat)
    (hx : Known a es x.id) (z : Known a es 0)
    (l : Every (fun p : Nat × Aux => c ≤ p.snd.id) ps) (h : correct a (actions x w ps i)) :
    let fs := Knowledge.run (actions x w ps i) es
    Ext a c es fs ∧ (active a x = true → Every (fun p : Nat × Aux => Known a fs p.snd.id) ps) := by
  induction ps generalizing es with
  | nil => exact ⟨Ext.refl _ _ _,fun _ => True.intro⟩
  | cons p ps ih =>
    rw [unroll] at h
    have u := (Knowledge.split _ _ _).mp h
    have t := pairOk x (lit p w) hx z (by rw [name]; exact l.left) u.left
    have v := ih (t.left.keep _ hx) (t.left.keep _ z) l.right u.right
    dsimp only
    rw [unroll,Knowledge.join]
    refine ⟨t.left.join v.left,fun e => ⟨?_,v.right e⟩⟩
    have g := t.right e
    rw [name] at g
    exact v.left.keep _ g
theorem rowWrite (xs : Signals) (x : Aux) (w : Bits) (i : Nat)
    (hx : Known a es x.id) (z : Known a es 0)
    (l : Every (fun y : Aux => c ≤ y.id) xs) (h : correct a (Emit.writeLog xs x w i).gates) :
    let fs := Knowledge.run (Emit.writeLog xs x w i).gates es
    Ext a c es fs ∧ (active a x = true → ∀ j, j < xs.length → Known a fs (xs.getD j Gen.root).id) := by
  have t := actionPass x w xs.enum i hx z (everyEnum l) h
  exact ⟨t.left,fun e => (enumEvery _ xs 0 Gen.root).mp (t.right e)⟩
#print axioms name
#print axioms actionPass
#print axioms rowWrite
end SatReview.Gen.Hist.VM.Knowledge
