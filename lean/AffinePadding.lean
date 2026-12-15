import AffineStream
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
variable {n m : Nat}

theorem sameClause (l : n ≤ m) (c : Clause n) (t : Bits) :
    putList putLit (c.map (padLiteral l)) t = putList putLit c t := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [List.map,putList,ih]
    rfl

theorem sameBody (l : n ≤ m) (g : CNF n) (t : Bits) :
    body (padSource l g) t = body g t := by
  unfold padSource body
  induction g with
  | nil => rfl
  | cons c g ih =>
    rw [List.map,putList,ih,sameClause]
    rfl

theorem startReverse (g : CNF n) (y t : Bits) :
    rev (pinOut n false y) (body g t) = rev y (body (start g) t) := by
  have l := pinReverse (padSource (Nat.le_succ n) g) (fresh n) false y t
  rw [sameBody] at l
  exact l

theorem gateReverse (h : Nat) (g : CNF (h+1)) (i : Fin (h+1)) (u : Bool) (y t : Bits) :
    rev (gateOut i.val h u y) (body g t) = rev y (body (gate g i (fresh h) u) t) := by
  unfold gateOut
  rw [ruleReverse,ruleReverse,ruleReverse,ruleReverse]
  rw [← sameBody (Nat.le_succ (h+1)) g t]
  rfl
#print axioms sameClause
#print axioms sameBody
#print axioms startReverse
#print axioms gateReverse
end SatReview.Gen.Hist.VM.Aff
