import RoundsMachine
namespace SatReview.Gen.Hist.VM.Rounds
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem exactHistory {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (width : Width g) (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (x j s : Bits) (r : Bank) (coins : Bits) :
    let d := instanceAt q g
    let y := putCNF g []
    run (Flow.program (machine q m)) (VM.pack (arena (beginAt q m d y x j s b r))) coins =
      (true,VM.pack (arena (endAt q m d y x j s b r))) :=
  Flow.execute (runLoop g q m width l b e x j s r) coins
#print axioms exactHistory
end SatReview.Gen.Hist.VM.Rounds
