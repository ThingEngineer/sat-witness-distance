import LaunchSource
namespace SatReview.Gen.Hist.VM.Launch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem same (q : Chance) (m : Program) (d : Input) (g : CNF d.n) (b z : Bits)
    (e : b.length = coinBudget q m d) :
    votedWitness q m d g (b++z) = votedWitness q m d g b :=
  congrArg (fun v => extract (atStage d v) g)
    (noLookahead (blockWidthFor q m d) (stageCap q d) (chooseNext q m d) (startStage d) b z
      (Nat.le_of_eq e.symm))
theorem suffix {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (h : Width g) (l : fitsAddress q g) (b : Bits)
    (e : b.length = coinBudget q m (instanceAt q g)) (z x j : Bits) (r : Bank) :
    let d := instanceAt q g
    let y := putCNF g []
    Executes (full q m) (Launch.input ⟨x,y,b++z,j⟩ r)
      (Harvest.done ⟨x,y,z,j⟩ (blockWidthFor q m d) []
        (SearchRanks.word (votedWitness q m d g b)) r) := by
  have u := Nat.le_add_right b.length z.length
  rw [← lenCat b z,e] at u
  have a := allStages g q m h l (b++z) u x j r
  have t := (cutCat b z).right
  rw [e] at t
  dsimp only at a
  rw [t,same q m (instanceAt q g) g b z e] at a
  exact a
#print axioms same
#print axioms suffix
end SatReview.Gen.Hist.VM.Launch
