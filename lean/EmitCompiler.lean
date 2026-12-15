import EmitAxes
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def compileLog (d : Input) : Logged (Gen.compile d) := by
  unfold Gen.compile
  apply seqLog (allocLog _)
  intro inputs
  apply seqLog (forceLog _)
  intro _
  apply seqLog (forceLog _)
  intro _
  apply seqLog (plusLog _ _ _ _ _)
  intro _
  apply seqLog (forceLog _)
  intro _
  apply seqLog (historyLog _ _ _ _ _)
  intro _
  apply seqLog (checkLog _ _ _)
  intro _
  apply seqLog (forceLog _)
  exact fun _ => scoringLog _ _ _

def gatesFor (x : Input) := (compileLog x 1).gates
theorem exactRows (x : Input) : expand (gatesFor x) = (record x).rows :=
  (compileLog x 1).agrees

theorem gateCount (gs : Gates) : gs.length ≤ (expand gs).length := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    rw [expand,rowLen,List.length_cons]
    have h := Nat.add_le_add (nonempty g) ih
    rw [Nat.add_comm 1] at h
    exact h

theorem countAt (x : Input) : (gatesFor x).length ≤ (owners x).length := by
  have h := gateCount (gatesFor x)
  rw [exactRows] at h
  exact Nat.le_trans h (Forge.rowCount x)
#print axioms exactRows
#print axioms gateCount
#print axioms countAt
end SatReview.Gen.Hist.VM.Emit
