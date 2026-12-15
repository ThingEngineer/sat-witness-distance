import QueryDock
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- The source arity is already in scheduler register 10. Duplicate it
-- while retaining the original, using workspace register 4 as scratch.
def duplicate : Listing := [.take 0 3 1 1,.put 5 false 2,.put 10 false 0]
def copies (a : RowsIn) (b : Bits) (n i j : Nat) (r : Bank) : Bank :=
  tally n::a.data::tally a.positions::tally a.triples::b::tally i::[]::[]::[]::[]::tally j::r

theorem dupRun (a : RowsIn) (b : Bits) (n i j : Nat) (r : Bank) :
    Runs duplicate (copies a b n i j r) (3*n+1) (copies a b 0 (i+n) (j+n) r) := by
  have u : At duplicate 0 (.take 0 3 1 1) := rfl
  induction n generalizing i j with
  | zero => exact take0 u [] _
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (3*n),Nat.add_assoc,
      Nat.add_succ i n,← Nat.succ_add i n,Nat.add_succ j n,← Nat.succ_add j n]
    let e := tally a.positions
    let f := tally a.triples
    let s := []::[]::[]::[]::tally j::r
    have z := take0 u (tally (n+1)) (a.data::e::f::b::tally i::s)
    have l := push5 (show At duplicate 1 (.put 5 false 2) from rfl) (tally n) a.data e f b (tally i) s
    have w := Step.put [tally n,a.data,e,f,b,tally (i+1),[],[],[],[]] (tally j) r
      (show At duplicate 2 (.put 10 false 0) from rfl)
    exact ((z.join l).join (Route.one w)).join (ih (i+1) (j+1))

def copyN := connect duplicate (transfer 5 0)
def copyTime (n : Nat) := 3*n+1+(2*n+1)

theorem copyRun (a : RowsIn) (b : Bits) (n : Nat) (r : Bank) :
    Runs copyN (tally n::waiting a b r) (copyTime n) (tally n::start a b n r) := by
  let e := tally a.positions
  let f := tally a.triples
  let tail := []::[]::[]::[]::tally n::r
  have z := transferRun (i:=5) (j:=0) (fun X Y => Y::a.data::e::f::b::X::tail)
    (fun Y => ⟨[Y,a.data,e,f,b],tail,rfl,fun _ => rfl⟩)
    (fun X => ⟨[],a.data::e::f::b::X::tail,rfl,fun _ => rfl⟩) (tally n) []
  rw [tallyLen,tallyRev] at z
  have t := dupRun a b n 0 0 r
  rw [Nat.zero_add] at t
  exact t.thenRun z
#print axioms dupRun
#print axioms copyRun
end SatReview.Gen.Hist.VM.Query
