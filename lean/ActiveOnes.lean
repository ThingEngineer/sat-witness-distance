import ActiveReturn
namespace SatReview.Gen.Hist.VM.Active
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def fill := each 1 (put 0 true)
def rank : Piece := ⟨fill.code,Forge.price fill⟩
theorem walk (d n k : Nat) (r : Bank) :
    Forge.Walk d 1 (put 0 true) n (ones k::Roster.ticks n::r)
      (ones (n+k)::[false]::r) := by
  induction n generalizing k with
  | zero => rw [Nat.zero_add]; exact Forge.Walk.nil _ _ _ _
  | succ n ih =>
    let u := Roster.ticks n
    have p := Forge.write d [] (ones k) (u::r) true
    have j := (once [ones k] u r p).append (ih (k+1))
    rw [Nat.add_comm 1] at j
    rw [Nat.succ_add]
    exact j
theorem fillOk (n : Nat) (r : Bank) :
    Executes Active.rank ([]::Roster.ticks n::r) (ones n::[]::r) := by
  let x : Bank := []::Roster.ticks n::r
  have l := Character.marks (k:=n) (Flow.field (x:=x) (.tail _ (.head _)))
  exact Flow.charge (Forge.Walk.exit [ones n] [] r (walk (Flow.mass x) n 0 r) l)
def blanks (r : Bank) : Bank := []::[]::[]::[]::[]::[]::r
def saved (y : Bits) (r : Bank) := y::blanks r
def move := Flow.join Clean (Flow.join Place Active.rank)
def arr (s : SurveyVotes.Tape) (p a n y t : Bits) (r : Bank) :=
  CleanInput y t (Roster.ticks (2^s.width)) p a n s.count s.margin (Roster.ticks s.width)
    s.gates s.owners s.records r
theorem moveOk (s : SurveyVotes.Tape) (p a n y : Bits) (v : HistoryState) (r : Bank) :
    Executes Active.move (arr s p a n y (historyBits v) r)
      (Revise.entry s v (saved y r)) := by
  let z := Roster.ticks (2^s.width)
  let u := Roster.ticks s.width
  let t := historyBits v
  have c := CleanOk y t z p a n s.count s.margin u s.gates s.owners s.records r
  have g := PlaceOk s.count s.margin u s.gates s.owners s.records z t y r
  exact Flow.link c (Flow.link g (fillOk s.width _))
#print axioms walk
#print axioms fillOk
#print axioms moveOk
end SatReview.Gen.Hist.VM.Active
