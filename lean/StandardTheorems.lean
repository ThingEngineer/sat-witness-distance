import StandardTail
namespace SatReview.Gen.Hist.VM.Standard
open Names Iso Aff TapeTM Measure Resize
def TheoremOne (pair : Bool) (D : Domain) :=
  (Standard.deterministic pair D Half ↔ TMCall.sameP) ∧
  (∀ α : Cuts.Positive, Cuts.below α Cuts.half →
    (Standard.deterministic pair D (Cuts.radius α) ↔ TMCall.sameP))
def TheoremTwo (pair : Bool) (D : Domain) :=
  ∀ p : Cuts.Positive, p.lower Cuts.half → Cuts.below p Cuts.one →
    (Standard.randomized pair D p ↔ TMCall.sameRP) ∧
    (Standard.randomized pair (uniqueOn D) p ↔ TMCall.sameRP)
def Corollary (pair : Bool) (D : Domain) :=
  (∀ p : Cuts.Positive, p.lower Cuts.half → Standard.late pair D p → TMCall.sameRP) ∧
  (Standard.high pair D ↔ TMCall.sameRP) ∧ (TMCall.sameRP → Standard.exponential pair D)
def Claims (pair : Bool) (D : Domain) := TheoremOne pair D ∧ TheoremTwo pair D ∧
  Corollary pair D ∧ Corollary pair (uniqueOn D)

theorem prove (pair : Bool) (D : Domain) (s : ∀ n g, restricted3 n g → D n g)
    (l : Eventual.Inside D) : Claims pair D := by
  have t := Eventual.sandwich s l
  have u := t.left
  have c (F : Domain) (a : Eventual.Covers F) (b : Eventual.Inside F) : Corollary pair F :=
    ⟨fun _ => lateHard pair a,highIff pair a b,amplify pair b⟩
  refine ⟨⟨(det pair D Half).trans (u.left.trans TMCall.pClasses.symm),
      fun α h => (det pair D _).trans ((u.right α h).trans TMCall.pClasses.symm)⟩,?_,
    c D (fun n g w => s n g w.left) l,
    c (uniqueOn D) (fun n g w => ⟨s n g w.left,w.right⟩) (fun n g w => l n g w.left)⟩
  intro p a b
  have r := t.right.left p a b
  exact ⟨(rand pair D p).trans (r.left.trans TMCall.rpClasses.symm),
    (rand pair (uniqueOn D) p).trans (r.right.trans TMCall.rpClasses.symm)⟩

theorem manuscript (pair : Bool) :
    Claims pair ordinary3 ∧ Claims pair restricted3 ∧
    Claims pair Eventual.exactly ∧ Claims pair Eventual.triples := by
  have a : ∀ n g, restricted3 n g → Eventual.triples n g := fun _ _ h => h.triples
  have b : Eventual.Inside Eventual.exactly := fun _ _ h c e => Nat.le_of_eq (h c e)
  exact ⟨prove pair _ (fun _ g => classWidth g) (fun _ _ v => v),
    prove pair _ (fun _ _ v => v) (fun _ g => classWidth g),
    prove pair _ (fun n g v => Eventual.inclusion n g (a n g v)) b,
    prove pair _ a (fun n g v => b n g (Eventual.inclusion n g v))⟩

theorem sheldonYoung (pair : Bool) :
    (Standard.deterministic pair ordinary3 Half ↔ TMCall.sameP) ∧
    (Standard.high pair ordinary3 ↔ TMCall.sameRP) :=
  ⟨(manuscript pair).left.left.left,(manuscript pair).left.right.right.left.right.left⟩
#print axioms prove
#print axioms manuscript
#print axioms sheldonYoung
end SatReview.Gen.Hist.VM.Standard
