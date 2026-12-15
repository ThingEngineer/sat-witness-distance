import QueryOccupancy
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
variable {n : Nat}
theorem nonzeroKey (c : Clause n) (h : Triple c) : ∃ i : Fin n, path c = keyAt i := by
  have z : 0 < top c := by
    cases h with
    | intro x p => cases p with
      | intro y p => cases p with
        | intro w p =>
          rw [p.left]
          exact Nat.lt_of_le_of_lt (Nat.zero_le x.idx.val) (topBound _ x (List.Mem.head _))
  have u := topLeast c n (fun x _ => x.idx.isLt)
  unfold path
  cases e : top c with
  | zero => rw [e] at z; cases z
  | succ a => rw [e] at u; exact ⟨⟨a,u⟩,rfl⟩

theorem suffixSeven (d : Input) (p : CNF (owners d).length) (c : Clause (owners d).length)
    (g : CNF (owners d).length) (e : formula d = p++(c::g)) :
    (bucket (path c) (indexed g).snd).length ≤ 7 := by
  have h : c ∈ formula d := by
    rw [e]
    exact (onEither c p (c::g)).mpr (Or.inr (List.Mem.head _))
  cases nonzeroKey c (physicalTriples d c h) with
  | intro i w =>
    have t := (sixOrSeven d i).right
    rw [e,degreeConcat,degree] at t
    rw [w]
    exact Nat.le_trans (occupancy g i) (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_trans (Nat.le_add_left _ _) t))
#print axioms nonzeroKey
#print axioms suffixSeven
end SatReview.Gen.Hist.VM.Query
