import SteadyGuard
namespace SatReview.Gen.Hist.VM.Steady
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def unit (p : Piece) : Forge.Block := ⟨p.code,_,accounts p.clock⟩
def select (p : Piece) (x : Bool) := if x then unit p else pass
def choose (p : Piece) := Forge.fork 0 (select p)
def choice (p : Piece) : Piece := ⟨(choose p).code,Forge.price (choose p)⟩
theorem branch {p : Piece} {r z : Bank} (h : Executes p ([]::r) z) :
    Executes (choice p) ([true]::r) z := by
  have l : Flow.mass ([]::r) ≤ Flow.mass ([true]::r) := by
    unfold Flow.mass arena
    repeat rw [emptyCost]
    rw [frameCost]
    repeat apply Nat.add_le_add_left
    exact Nat.add_le_add_right (by decide : 1 ≤ 3) _
  apply Flow.charge (p:=choose p)
  apply chooseBit [] [] r true (select p)
  exact ⟨Runs.grow h (monotoneClock p.clock l)⟩
theorem skip (p : Piece) (r : Bank) : Executes (choice p) ([false]::r) ([]::r) := by
  apply Flow.charge (p:=choose p)
  exact chooseBit [] [] r false (select p) (idle _ _)
#print axioms branch
#print axioms skip
end SatReview.Gen.Hist.VM.Steady
