import LaunchPrepare
namespace SatReview.Gen.Hist.VM.Launch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def boot (q : Chance) (m : Program) :=
  make (getRounds (Schedule.params q m)) (getAllot (Schedule.params q m))
theorem bootOk {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program) (x j b : Bits) (r : Bank) :
    let d := instanceAt q g
    let y := putCNF g []
    Executes (boot q m) (Launch.input ⟨x,y,b,j⟩ r)
      (Rounds.beginAt q m d y x j [] b r) := by
  have a := makeOk (getRounds (Schedule.params q m)) (getAllot (Schedule.params q m))
    ⟨x,putCNF g [],b,j⟩ r
  dsimp only at a
  rw [allotExact,roundsExact,countExact] at a
  exact a
def full (q : Chance) (m : Program) := Flow.join (boot q m) (Harvest.full q m)
theorem allStages {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (h : Width g) (l : fitsAddress q g) (b : Bits)
    (u : coinBudget q m (instanceAt q g) ≤ b.length) (x j : Bits) (r : Bank) :
    let d := instanceAt q g
    let y := putCNF g []
    Executes (full q m) (Launch.input ⟨x,y,b,j⟩ r)
      (Harvest.done ⟨x,y,b.drop (coinBudget q m d),j⟩ (blockWidthFor q m d) []
        (SearchRanks.word (votedWitness q m d g b)) r) :=
  Flow.link (bootOk g q m x j b r) (Harvest.integrated g q m h l b u x j [] r)
#print axioms bootOk
#print axioms allStages
end SatReview.Gen.Hist.VM.Launch
