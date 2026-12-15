import KnowledgeReached
namespace SatReview.Gen.Hist.VM.Quotas
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def rate (r : Nat) := 4 * ((16 + 8*r) * (r + 1 + 2*(r*r)))
theorem fee (n r : Nat) : rate r*n = deviation n r := by
  rw [rate,deviation,Rank.reassoc,Nat.mul_comm _ n]
def sample (q : Chance) (m : Program) (y : Bits) :=
  sampleSize q (rounds (Schedule.params q m) y)
def amount (q : Chance) (m : Program) (y : Bits) := rate (addr (Schedule.params q m) y)
def getSample (q : Chance) (m : Program) : Calc (sample q m) :=
  ((Calc.const 16).mul (getRounds (Schedule.params q m))).mul (Calc.const (square (markScale q)))
def getAmount (q : Chance) (m : Program) : Calc (amount q m) :=
  let v := getAddr (Schedule.params q m)
  (Calc.const 4).mul (((Calc.const 16).add ((Calc.const 8).mul v)).mul
    ((v.add (Calc.const 1)).add ((Calc.const 2).mul (v.mul v))))
theorem exactSize {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program) (v : HistoryState) :
    sample q m (putCNF g []) = sampleSize q (stageCap q (instanceAt q g)) ∧
    amount q m (putCNF g []) * v.fst.length = Ballot.margin (Replay.params g q v) := by
  rw [sample,amount,roundsExact,Query.addressExact,fee]
  exact ⟨rfl,rfl⟩
def front (h : Head) : Bank := [h.x,h.y,h.tape,h.level]
def suffix (k : Nat) (r : Bank) := []::[]::Roster.ticks k::r
def desk (h : Head) (w : Bits) (k : Nat) (r : Bank) :=
  Quotas.front h ++ (w::suffix k r)
def skip := fetch 4 5 ;; wipe 5
def skipList := each 4 skip
#print axioms fee
#print axioms exactSize
end SatReview.Gen.Hist.VM.Quotas
