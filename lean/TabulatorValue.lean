import TabulatorSetup
namespace SatReview.Gen.Hist.VM.Tabulator
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def applyC {f : Bits → Nat} (c : Calc f) := Flow.join (Survey.compute c) Survey.turn
def head (y : Bits) : Head := ⟨[],y,[],[]⟩
theorem applyOk {f : Bits → Nat} (c : Calc f) (y : Bits) (r : Bank) :
    Executes (applyC c) (cell (Tabulator.head y) 0 [] r)
      (cell (Tabulator.head y) 0 (Roster.ticks (f y)) r) :=
  Flow.link (Survey.computeOk c (Tabulator.head y) r)
    (Survey.turnOk [] y [] [] (f y) (inputs y r))
def extra (t u k c : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::t::u::k::[]::[]::c::[]::r
def start (y : Bits) (r : Bank) := Selector.start (Tabulator.head y) (extra [] [] [] [] r)
def keep (y : Bits) (k n c : Nat) (r : Bank) :=
  Roster.ticks k::Roster.ticks n::Roster.ticks c::y::r
def plan {f g h j : Bits → Nat} (a : Calc f) (b : Calc g) (c : Calc h) (d : Calc j) :=
  Flow.join Survey.measure (Flow.join (Flow.join (applyC a) Tabulator.Rows)
    (Flow.join (Flow.join (applyC b) Dim) (Flow.join (Flow.join (applyC c) Tabulator.Width)
      (Flow.join (Flow.join (applyC d) Copies) Setup))))
theorem planOk {f g h j : Bits → Nat} (a : Calc f) (b : Calc g) (c : Calc h) (d : Calc j)
    (y : Bits) (r : Bank) :
    Executes (Tabulator.plan a b c d) (Tabulator.start y r)
      ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::Roster.ticks (f y)::Roster.ticks (g y)::Roster.ticks (h y)::
        keep y (h y) (g y) (j y) r) := by
  let t := Roster.ticks (f y)
  let u := Roster.ticks (g y)
  let k := Roster.ticks (h y)
  let v := Roster.ticks (j y)
  let z := tally (Schedule.span y)
  let w := tally (Schedule.width y)
  let n := tally (counts y).fst
  have p := Survey.measureOk (Tabulator.head y) (extra [] [] [] [] r)
  have q := Flow.link (applyOk a y (extra [] [] [] [] r)) (RowsOk y t z w n r)
  have s := Flow.link (applyOk b y (extra t [] [] [] r)) (DimOk y u z w n t r)
  have l := Flow.link (applyOk c y (extra t u [] [] r)) (WidthOk y k z w n t u r)
  have m := Flow.link (applyOk d y (extra t u k [] r)) (CopiesOk y v z w n t u k r)
  exact Flow.link p (Flow.link q (Flow.link s (Flow.link l (Flow.link m
    (SetupOk y z w n t u k v r)))))
#print axioms applyOk
#print axioms planOk
end SatReview.Gen.Hist.VM.Tabulator
