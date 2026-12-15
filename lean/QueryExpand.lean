import QueryUnroll
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
variable {n : Nat} (h k b : Bits) (r : Bank)
theorem expandLitList (c : Clause n) (t y : Bits) (D : Nat) (l : n ≤ D) :
    Route expandCode ⟨0,buf (compactClause c t) h k b 0 y r⟩ (fieldFee D * c.length)
      ⟨0,buf t h k b 0 (fields c y) r⟩ := by
  induction c generalizing t with
  | nil => exact Route.stay _
  | cons x c ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact (ih _).join (unroll h k b _ r _ _ t D (Nat.le_trans (Nat.le_of_lt x.idx.isLt) l))

theorem expandAll (g : CNF n) (t : Bits) (a : trueTriples g) (D : Nat) (l : n ≤ D) :
    Route expandCode ⟨0,buf (compactList g t) h k b 0 [] r⟩ (fieldFee D * 3 * g.length)
      ⟨0,buf t h k b 0 (stream g) r⟩ := by
  induction g generalizing t with
  | nil => exact Route.stay _
  | cons c g ih =>
    have sz : c.length = 3 := by
      cases a c (List.Mem.head _) with
      | intro _ p => cases p with
        | intro _ q => cases q with
          | intro _ u => rw [u.left]; rfl
    have w := expandLitList h k b r c t (stream g) D l
    rw [sz] at w
    rw [List.length_cons,Nat.mul_succ]
    exact (ih _ (fun x j => a x (List.Mem.tail _ j))).join w

theorem expanded (g : CNF n) (a : trueTriples g) (D : Nat) (l : n ≤ D) :
    Runs expandCode (buf (compactList g []) h k b 0 [] r) (fieldFee D * 3 * g.length + 1)
      (buf [] h k b 0 (stream g) r) :=
  (expandAll h k b r g [] a D l).join (take0
    (show At expandCode 0 (.take 0 15 1 2) from rfl) [] _)
#print axioms expandLitList
#print axioms expandAll
#print axioms expanded
end SatReview.Gen.Hist.VM.Query
