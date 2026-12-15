import QuotasDrop
namespace SatReview.Gen.Hist.VM.Quotas
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {d : Nat}
theorem dropOne (h : Head) (k n : Nat) (w : Bits) (r : Bank)
    (l : (putNumber n w).length ≤ d) :
    Good d Quotas.skip (desk h (putNumber n w) k r) (desk h w k r) :=
  DropOk h.x h.y h.tape h.level (Forge.binary n) w ([]::Roster.ticks k::r)
    (Matrix.divide (Forge.binary n) w l).left
theorem walk (h : Head) (k : Nat) (ns : List Nat) (w : Bits) (r : Bank)
    (l : (putList putNumber ns w).length ≤ d) :
    Forge.Walk d 4 Quotas.skip ns.length (desk h (putList putNumber ns w) k r)
      (desk h (false::w) k r) := by
  induction ns with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons n ns ih =>
    have p : (putNumber n (putList putNumber ns w)).length ≤ d := Nat.le_of_succ_le l
    have a := once (Quotas.front h) (putNumber n (putList putNumber ns w)) (suffix k r)
      (dropOne h k n _ r p)
    have t := a.append (ih (Nat.le_trans (numberMonotone _ _) p))
    rw [Nat.add_comm 1] at t
    exact t
def skipMap := Quotas.skip ;; skipList
theorem skipOk (h : Head) (k : Nat) (m : MapData) (w : Bits) (r : Bank)
    (l : (putMap m w).length ≤ d) : Good d skipMap (desk h (putMap m w) k r) (desk h w k r) := by
  have p := Nat.le_trans (numberMonotone m.q (putList putNumber m.kept w)) l
  have t := Nat.le_trans (listMinimum putNumber numberMonotone m.kept w) p
  have v := Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) t
  exact (dropOne h k m.q _ r l).next
    (Forge.Walk.exit (Quotas.front h) w (suffix k r) (walk h k m.kept w r p) v)
#print axioms dropOne
#print axioms walk
#print axioms skipOk
end SatReview.Gen.Hist.VM.Quotas
