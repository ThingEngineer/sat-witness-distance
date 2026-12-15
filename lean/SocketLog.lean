import SocketColumn
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
structure Pins where
  p : Constants
  addr : Bus
  u : Signals
  v : Signals
  i : Nat

def planP (a : Pins) (j : Nat) := ports a.p a.addr a.u a.v j a.i
def recordsP (a : Pins) (j : Nat) :=
  (stepLog (p:=port a.p a.addr a.u a.v) (x:=[]) (n:=j)
    (fun _ ys => seqLog (linkLog _ _) (fun _ =>
      seqLog (dataLog _) (fun v => unitLog (v::ys)))) a.i).gates

theorem newRecord (a : Pins) (j : Nat) :
    recordsP a (j+1) = recordsP a j ++ triple (a.addr.getD j a.p.zero)
      (a.u.getD j root) (a.v.getD j root) (a.i+j) := by
  rw [← portsNext a.p a.addr a.u a.v a.i j]
  rfl

theorem newWire (a : Pins) (j : Nat) :
    (planP a (j+1)).value = plain (a.i+j) :: (planP a j).value := by
  rw [← portsNext a.p a.addr a.u a.v a.i j]
  rfl

theorem nextSignal {d : Nat} (xs : Signals) (h : small d xs) (j : Nat) (l : j < xs.length) :
    xs.drop j = xs.getD j root :: xs.drop (j+1) ∧ short d (xs.getD j root) := by
  induction xs generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ l)
  | cons x xs ih =>
    cases j
    · exact ⟨rfl,h.left⟩
    · exact ih h.right _ (Nat.lt_of_succ_lt_succ l)

theorem gone (xs : Signals) : xs.drop xs.length = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih
#print axioms newRecord
#print axioms newWire
#print axioms nextSignal
#print axioms gone
end SatReview.Gen.Hist.VM.Socket
