import ResizeOutput
namespace SatReview.Gen.Hist.VM.Resize
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def port (x a : Bits) (r : Bank) := x::[]::[]::[]::[]::[]::[]::a::[]::r
def headCode := Forge.put 7 false ;; Forge.each 0 (Forge.put 7 true)
def parseP : Piece := ⟨headCode.code,Forge.price headCode⟩
theorem consume (d n i : Nat) (s : Bits) (r : Bank) :
    Laps d 0 (Forge.put 7 true) n (port (unary n s) (unary i []) r)
      (port s (unary (i+n) []) r) := by
  induction n generalizing i with
  | zero => exact Forge.done d _ [] s ([]::[]::[]::[]::[]::[]::unary i []::[]::r)
  | succ n ih =>
    have e := ih (i+1)
    rw [Nat.add_right_comm i 1 n] at e
    exact Forge.lap [] (unary n s) ([]::[]::[]::[]::[]::[]::unary i []::[]::r)
      (Forge.write d [unary n s,[],[],[],[],[],[]] (unary i []) ([]::r) true) e

theorem headerOk (j : Nat) (s : Bits) (r : Bank) :
    Executes parseP (port (unary j s) [] r) (port s (unary j []) r) := by
  let d := Flow.mass (port (unary j s) [] r)
  have l : (unary j s).length ≤ d := Flow.field (.head _)
  rw [unarySize] at l
  have k := Nat.le_trans (Nat.le_succ j) (Nat.le_trans (Nat.le_add_right _ _) l)
  have h := consume d j 0 s r
  rw [Nat.zero_add] at h
  exact Flow.charge (p:=headCode)
    ((Forge.write d [unary j s,[],[],[],[],[],[]] [] ([]::r) false).next (Forge.finish h k))
#print axioms consume
#print axioms headerOk
end SatReview.Gen.Hist.VM.Resize
