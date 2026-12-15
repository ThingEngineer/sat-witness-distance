import QueryRebase
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Scheduler block 5 moves into local register 3 (global 14).
def receive := connect (transfer 5 6) (transfer 6 14)
def moveTime (t : Nat) := 2*t+1+(2*t+1)

def dock (h : Head) (t : Nat) (s : Bits) (r : Bank) : Bank :=
  [h.x,h.y,h.tape,h.level,tally t,[],[],s,tally (Schedule.span h.y),tally (Schedule.width h.y),
    tally (counts h.y).fst] ++ r
def waiting (a : RowsIn) (b : Bits) (r : Bank) := start a b 0 r

theorem receiveRun (h : Head) (t : Nat) (s : Bits) (a : RowsIn) (b : Bits) (r : Bank) :
    Runs receive (slot h (tally t) b s (inputs h.y (waiting a [] r))) (moveTime b.length)
      (dock h t s (waiting a b r)) := by
  let u := tally (Schedule.span h.y)
  let v := tally (Schedule.width h.y)
  let c := tally (counts h.y).fst
  let d := a.data
  let e := tally a.positions
  let f := tally a.triples
  let tail := []::[]::[]::[]::[]::[]::r
  let rest := s::u::v::c::d::e::f::[]::tail
  have j := transferRun (i:=5) (j:=6) (fun X Y => h.x::h.y::h.tape::h.level::tally t::X::Y::rest)
    (fun Y => ⟨[h.x,h.y,h.tape,h.level,tally t],Y::rest,rfl,fun _ => rfl⟩)
    (fun X => ⟨[h.x,h.y,h.tape,h.level,tally t,X],rest,rfl,fun _ => rfl⟩) b []
  have k := transferRun (i:=6) (j:=14) (fun X Y => h.x::h.y::h.tape::h.level::tally t::[]::X::s::u::v::c::d::e::f::Y::tail)
    (fun Y => ⟨[h.x,h.y,h.tape,h.level,tally t,[]],s::u::v::c::d::e::f::Y::tail,rfl,fun _ => rfl⟩)
    (fun X => ⟨[h.x,h.y,h.tape,h.level,tally t,[],X,s,u,v,c,d,e,f],tail,rfl,fun _ => rfl⟩) (rev b []) []
  rw [revLen,List.length_nil,Nat.add_zero,undo] at k
  exact j.thenRun k
#print axioms receiveRun
end SatReview.Gen.Hist.VM.Query
