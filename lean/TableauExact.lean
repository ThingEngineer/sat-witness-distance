import TableauInitial
namespace SatReview.Gen.Hist.VM.Tableau
open Names Iso
structure Valid (p : Spec) (x : Bits) (m : Marks) : Prop where
  start : Initial p x m
  steps : ∀ t, t < p.time.bound x.length → Rules p.code (cells p x) t m
  finish : ∀ i, i ≤ p.code.length → m.ctrl (p.time.bound x.length) i → success p.code i = true

theorem observed (c : Code) (s : State) : success c (pc c s.pc) = finalBit c s := by
  have a (i : Nat) : success c i =
      (match c.get? i with | some (.stop v) => v | _ => false) := rfl
  rw [a,(address _ _).right]
  rfl

theorem sound {p : Spec} {x : Bits} {m : Marks} (h : Valid p x m) : language p x := by
  cases extract h.start with
  | intro w e =>
    have a (t : Nat) (l : t ≤ p.time.bound x.length) :
        Contains p.code (cells p x) t m (trace p x w t) := by
      induction t with
      | zero => exact e.right
      | succ t ih => exact follows (ih (Nat.le_trans (Nat.le_succ _) l)) (h.steps _ l) (sentinel p x w e.left _ l)
    refine ⟨w,e.left,?_⟩
    unfold acceptsAt
    rw [← observed]
    exact h.finish _ (address _ _).left (a _ (Nat.le_refl _)).here

theorem exactTable (p : Spec) (x : Bits) :
    language p x ↔ ∃ m : Marks, Valid p x m := by
  constructor
  · intro h
    cases h with
    | intro w e =>
      refine ⟨honest p.code (trace p x w),initialOk p x w e.left,?_,?_⟩
      · intro t l
        exact writes (s:=trace p x w) rfl (sentinel p x w e.left _ l)
      intro i _ u
      have v : i = pc p.code (trace p x w (p.time.bound x.length)).pc := u
      rw [v,observed]
      exact e.right
  intro a
  cases a with
  | intro m h => exact sound h

theorem characterization {L : Language} (h : InNP L) :
    ∃ p : Spec, ∀ x, L x ↔ ∃ m : Marks, Valid p x m := by
  cases normal h with
  | intro p e => exact ⟨p,fun x => Iff.trans (e x) (exactTable p x)⟩
#print axioms observed
#print axioms sound
#print axioms exactTable
#print axioms characterization
end SatReview.Gen.Hist.VM.Tableau
