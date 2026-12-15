import SurveyMeasure
namespace SatReview.Gen.Hist.VM.Survey
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def convert : Listing := [.take 4 2 1 1,.put 7 true 0]
theorem raw (a b c e : Bits) (n : Nat) (s : Bits) (r : Bank) :
    Runs convert (a::b::c::e::tally n::[]::[]::s::r) (2*n+1)
      (a::b::c::e::[]::[]::[]::markers n s::r) := by
  have k : At convert 0 (.take 4 2 1 1) := rfl
  induction n generalizing s with
  | zero => exact pull4 k a b c e [] ([]::[]::s::r)
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),Nat.add_assoc,← markersSucc]
    exact ((pull4 k a b c e (tally (n+1)) ([]::[]::s::r)).join
      (push7 (show At convert 1 (.put 7 true 0) from rfl) a b c e (tally n) [] [] s r)).join
        (ih (true::s))
def turnCode := connect (push 7 false) convert
def turn : Piece := ⟨rebase 4 turnCode,(lin 2 2).clock⟩
theorem turnOk (a b c e : Bits) (n : Nat) (r : Bank) :
    Executes turn (a::b::c::e::tally n::[]::[]::[]::r)
      (a::b::c::e::[]::[]::[]::Roster.ticks n::r) := by
  let x := a::b::c::e::tally n::[]::[]::[]::r
  have l : (tally n).length ≤ Flow.mass x := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  rw [tallyLen] at l
  have t : 1+(2*n+1) ≤ 2*Flow.mass x+2 := by
    rw [Nat.add_comm 1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 l) 2
  have p := (pushRun [a,b,c,e,tally n,[],[]] [] r false).thenRun (raw a b c e n [false] r)
  exact runSafe [[],[],[],[]] (p.grow (Nat.le_trans t ((lin 2 2).covers _)))
#print axioms raw
#print axioms turnOk
end SatReview.Gen.Hist.VM.Survey
