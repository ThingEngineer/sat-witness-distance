import HarvestBound
namespace SatReview.Gen.Hist.VM.Harvest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pad (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def done (h : Head) (t : Nat) (s u : Bits) (r : Bank) :=
  context h t s ++ arena (Harvest.output u (pad r))
def full (q : Chance) (m : Program) :=
  Flow.join (Rounds.machine q m) (Active.under 15 (machine q m))
theorem integrated {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (h : Width g) (l : fitsAddress q g) (b : Bits)
    (u : coinBudget q m (instanceAt q g) ≤ b.length) (x j s : Bits) (r : Bank) :
    let d := instanceAt q g
    let y := putCNF g []
    Executes (full q m) (Rounds.beginAt q m d y x j s b r)
      (done ⟨x,y,b.drop (coinBudget q m d),j⟩ (blockWidthFor q m d) s
        (SearchRanks.word (votedWitness q m d g b)) r) := by
  let d := instanceAt q g
  let a := context ⟨x,putCNF g [],b.drop (coinBudget q m d),j⟩ (blockWidthFor q m d) s
  have e := Active.localRun (localOk g q m h l b u (pad r)) (arena a)
  exact Flow.link (Rounds.runLoop g q m h l b u x j s r) e
theorem exactVote {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (h : Width g) (l : fitsAddress q g) (b : Bits)
    (u : coinBudget q m (instanceAt q g) ≤ b.length) (x j s : Bits) (r : Bank) (coins : Bits) :
    let d := instanceAt q g
    let y := putCNF g []
    run (Flow.program (full q m)) (VM.pack (arena (Rounds.beginAt q m d y x j s b r))) coins =
      (true,VM.pack (arena (done ⟨x,y,b.drop (coinBudget q m d),j⟩ (blockWidthFor q m d) s
        (SearchRanks.word (votedWitness q m d g b)) r))) :=
  Flow.execute (integrated g q m h l b u x j s r) coins
#print axioms integrated
#print axioms exactVote
end SatReview.Gen.Hist.VM.Harvest
