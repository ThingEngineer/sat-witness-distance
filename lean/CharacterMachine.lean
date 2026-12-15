import CharacterRow
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def row (k t : Nat) (as : List Nat) :=
  values k t (Walsh.readCodes as) (List.range as.length)
def code := each 1 column
def machine : Piece := ⟨Character.code.code,Forge.price Character.code⟩
theorem count (k : Nat) (as : List Nat) : as.length ≤ (Character.codes k as).length := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    apply Nat.succ_le_succ
    rw [frameLength]
    exact Nat.le_trans ih (Nat.le_add_left _ _)
theorem correct {d k : Nat} (t : Nat) (as : List Nat) (r : Bank)
    (l : k ≤ d) (b : as.length ≤ d) :
    Good d Character.code (desk [] (Character.codes k as) (Direct.word k t) r)
      (desk (Character.row k t as) [] (Direct.word k t) r) :=
  Forge.Walk.exit [Character.row k t as] [] ([]::[]::Direct.word k t::r)
    (rowOk t as (Walsh.readCodes as) [] r (fun _ _ => rfl) l) b
theorem generated (k t : Nat) (as : List Nat) (r : Bank) :
    Executes machine (desk [] (Character.codes k as) (Direct.word k t) r)
      (desk (Character.row k t as) [] (Direct.word k t) r) := by
  let x := desk [] (Character.codes k as) (Direct.word k t) r
  have h : (Direct.word k t).length ≤ Flow.mass x :=
    Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  rw [Direct.word,serializeLength] at h
  have u := Nat.le_trans (count k as) (Flow.field (x:=x) (.tail _ (.head _)))
  exact Flow.charge (p:=Character.code) (correct t as r h u)
#print axioms count
#print axioms correct
#print axioms generated
end SatReview.Gen.Hist.VM.Character
