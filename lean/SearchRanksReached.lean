import SearchRanksExtract
namespace SatReview.Gen.Hist.VM.SearchRanks
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def last (q : Chance) (m : Program) (d : Input) (b : Bits) :=
  atStage d (lastVote q (blockWidthFor q m d) m d b)
theorem legal {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (h : Width g) (l : fitsAddress q g) (b : Bits)
    (u : coinBudget q m (instanceAt q g) ≤ b.length) :
    Legal (last q m (instanceAt q g) b) g := by
  let d := instanceAt q g
  have v := validBase g q m l
  exact Complete.prefixLegal v.left v.right.left (stageCap q d) 0 (startStage d)
    v.right.right (Complete.initialLegal g q h l) b u
theorem reached {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (h : Width g) (l : fitsAddress q g) (b : Bits)
    (u : coinBudget q m (instanceAt q g) ≤ b.length) (r : Bank) (coins : Bits) :
    let d := instanceAt q g
    let a := last q m d b
    run (Flow.program machine) (VM.pack (arena (SearchRanks.input g a.r a.maps a.limit r))) coins =
      (true,VM.pack (arena (finished g a.r a.maps a.limit (votedWitness q m d g b) r))) :=
  Flow.execute (extracted (last q m (instanceAt q g) b) g (legal g q m h l b u) r) coins
#print axioms legal
#print axioms reached
end SatReview.Gen.Hist.VM.SearchRanks
