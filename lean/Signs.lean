import ArcFrequency
namespace SatReview.Gen.Hist
open Names
variable {n : Nat}
theorem pairedSigns {g : CNF n} {xs ys zs : Group n} (p : Paired n g xs ys zs)
    (i : Fin n) : (i ∈ xs → Shows g i false) ∧ (i ∈ ys → Shows g i true) := by
  induction p with
  | nil => exact ⟨(fun h => by cases h),(fun h => by cases h)⟩
  | add a b c _ ih =>
    constructor
    · intro u
      cases u with
      | head => exact ⟨_,List.Mem.head _,List.Mem.head _⟩
      | tail _ e =>
        cases ih.left e with
        | intro d h => exact ⟨d,List.Mem.tail _ (List.Mem.tail _ h.left),h.right⟩
    · intro u
      cases u with
      | head => exact ⟨_,List.Mem.head _,List.Mem.tail _ (List.Mem.head _)⟩
      | tail _ e =>
        cases ih.right e with
        | intro d h => exact ⟨d,List.Mem.tail _ (List.Mem.tail _ h.left),h.right⟩

theorem cycleFacts (q : Input) (i : Fin (owners q).length) :
    degree i (allCycles (owners q)) = 6 ∧ ∀ s, Shows (allCycles (owners q)) i s := by
  have l := coveredPosition _ i
  cases physicalRoles q with
  | intro x u =>
    cases u with
    | intro y v =>
      cases v with
      | intro z w =>
        have a := w.right.left
        have b := w.right.right.left
        have c := w.right.right.right
        have px := (a.right i).mpr l
        have py := (b.right i).mpr l
        have pz := (c.right i).mpr l
        constructor
        · rw [pairedDegree w.left (internalTriples q),freqOne a.left px,
              freqOne b.left py,freqOne c.left pz]
        · intro s
          cases s with
          | false => exact (pairedSigns w.left i).left px
          | true => exact (pairedSigns w.left i).right py

theorem physicalSigns (q : Input) (i : Fin (owners q).length) (s : Bool) :
    Shows (formula q) i s := by
  cases (cycleFacts q i).right s with
  | intro c u => exact ⟨c,(onEither c _ _).mpr (Or.inr u.left),u.right⟩

theorem degreeConcat (i : Fin n) (g h : CNF n) : degree i (g ++ h) = degree i g + degree i h := by
  induction g with
  | nil => exact (Nat.zero_add _).symm
  | cons c cs ih => rw [List.cons_append,degree,degree,ih,Nat.add_assoc]
#print axioms pairedSigns
#print axioms cycleFacts
#print axioms physicalSigns
#print axioms degreeConcat
end SatReview.Gen.Hist
