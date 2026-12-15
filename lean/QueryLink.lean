import QueryFootprint
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Entry is a framed bank on the left stack. No boot code is required.
def linkedCode (P : Listing) := link (offset P) 0 P
def cursor (P : Listing) (s : Config) := base (offset P s.pc) s.data

variable {P : Listing} {s u : Config}
theorem linkedAt {i : Nat} {op : Ins} (e : At P i op) :
    Loaded (linkedCode P) (offset P i) (expand (offset P) (offset P i) op) := by
  have a := lookupLink (a:=offset P) (p:=0) (loaded (linkedCode P)) e
  rw [Nat.zero_add] at a
  exact a

theorem cursorStep (h : Step P s u) :
    ∃ d, d ≤ rate (size s) ∧ Path (linkedCode P) (cursor P s) d (cursor P u) := by
  cases h with
  | put xs x ys h =>
    have a := costPrefix xs (x::ys)
    exact ⟨_,Nat.add_le_add (Nat.add_le_add_right a 2) a,writePath (linkedAt h) rfl x ys⟩
  | take xs x ys h =>
    have a := costPrefix xs (x::ys)
    have z := readPath (xs:=xs) (linkedAt h) rfl x ys
    cases x with
    | nil => exact ⟨_,Nat.add_le_add (Nat.add_le_add_right a 2) a,z⟩
    | cons v _ => cases v <;> exact ⟨_,Nat.add_le_add (Nat.add_le_add_right a 2) a,z⟩
#print axioms linkedAt
#print axioms cursorStep
end SatReview.Gen.Hist.VM.Query
