import PanelsSpace
namespace SatReview.Gen.Hist.VM.Panels
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {b : Gen.Block} {xs : Signals} {i c s : Nat} {g y u : Bits} {r : Bank}
def unit : Forge.Block := ⟨Duplex.machine.code,_,accounts Duplex.machine.clock⟩
def code := each 8 Panels.unit
def front (b : Gen.Block) (xs : Signals) (i : Nat) (g : Bits) : Bank :=
  [g,Signal.digit i,[],[],outputBits xs [],[],[],Duplex.ticks b]
theorem walk (p : Columns.rectangular b) (a : Tile.signed xs)
    (l : xs.length = (b.width+b.width)*c) (h : Cover b xs i c g y u r s) :
    Forge.Walk (space s) 8 Panels.unit c (Panels.start b xs i c g y u r)
      (Panels.finish b xs i c g y u r) := by
  induction c generalizing xs i g u with
  | zero =>
    rw [Nat.mul_zero] at l
    cases xs with
    | nil => exact Forge.Walk.nil _ _ _ _
    | cons => cases l
  | succ c ih =>
    have t := Duplex.generated b xs i c g y u r p a (enough l) h.key
    have w : Good (space s) Panels.unit (Panels.start b xs i c g y u r)
        (Panels.start b (Duplex.rest b xs) (Duplex.product b xs i).next c
          (edge b xs i g) y (out b xs i u) r) :=
      ⟨Runs.grow t (monotoneClock Duplex.machine.clock (paid h))⟩
    have v := once (front b xs i g) (Roster.ticks c) (Duplex.tail b y u [] ([]::r)) w
    have m := v.append (ih (Duplex.signs _ _ (Duplex.signs xs b.width a).right).right
      (len l) (shorter h l))
    rw [Nat.add_comm 1] at m
    rw [Panels.finish,cursor,printStep,writeStep]
    exact m
def ended (b : Gen.Block) (xs : Signals) (i c : Nat) (g y u : Bits) (r : Bank) :=
  front b [] (Panels.done b xs i c).next (printed b xs i c g) ++
    ([]::Duplex.tail b y (written b xs i c u) [] ([]::r))
theorem generate (p : Columns.rectangular b) (a : Tile.signed xs)
    (l : xs.length = (b.width+b.width)*c) (h : Cover b xs i c g y u r s) :
    Good (space s) Panels.code (Panels.start b xs i c g y u r)
      (ended b xs i c g y u r) :=
  Forge.Walk.exit (front b [] (Panels.done b xs i c).next (printed b xs i c g)) []
    (Duplex.tail b y (written b xs i c u) [] ([]::r)) (walk p a l h)
    (Nat.le_trans (Character.marks h.copies) (Nat.le_add_left _ _))
#print axioms walk
#print axioms generate
end SatReview.Gen.Hist.VM.Panels
