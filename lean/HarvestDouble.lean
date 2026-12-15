import SearchRanksReached
namespace SatReview.Gen.Hist.VM.Harvest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def doubleCost : Budget twiceTime :=
  together (lin 3 1) (together ((Budget.fixed 2).mul ((Budget.fixed 2).mul Budget.size))
    (Budget.fixed 1))
def twice : Forge.Block := ⟨rebase 4 Schedule.twiceCode,twiceTime,doubleCost⟩
def add (v : Bool) := if v then put 4 false else pass
def digitCode := twice ;; Forge.fork 0 Harvest.add
def buf (x : Bits) (n : Nat) (r : Bank) :=
  Schedule.mem ⟨x,[],[],[]⟩ n 0 [] r
theorem digitOk {d n : Nat} (l : n ≤ d) (v : Bool) (x : Bits) (r : Bank) :
    Forge.Walk d 0 digitCode 1 (Harvest.buf (true::v::x) n r)
      (Harvest.buf x (bit v+2*n) r) := by
  let a : Head := ⟨v::x,[],[],[]⟩
  have t : Good d twice (Harvest.buf (v::x) n r) (Harvest.buf (v::x) (2*n) r) :=
    ⟨(runSafe [[],[],[],[]] (doubleRun a [] r n)).grow (twiceMono l)⟩
  apply once [] (v::x) ([]::[]::[]::tally n::[]::[]::[]::r)
  apply t.next
  apply chooseBit [] x ([]::[]::[]::tally (2*n)::[]::[]::[]::r) v Harvest.add
  rw [Nat.add_comm (bit v)]
  cases v with
  | false => exact idle _ _
  | true => exact Forge.write d [x,[],[],[]] (tally (2*n)) ([]::[]::[]::r) false
#print axioms digitOk
end SatReview.Gen.Hist.VM.Harvest
