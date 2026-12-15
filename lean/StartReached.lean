import StartContinue
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def correctCut (d : Input) :=
  (∀ j, (∃ a, valid a (tested d) ∧ readRank a d.extra = j) ↔ j < d.limit) ∧
  ∀ a b, valid a (tested d) → valid b (tested d) →
    readRank a d.extra = readRank b d.extra → preserve a b (lengthID d.extra)

theorem correctStage {q : Chance} {d : Input} {v : HistoryState}
    (h : shrinking q d v) : correctCut (atStage d v) := by
  have l := (sumDrop (Nat.lt_of_lt_of_le (scalePos q) (Nat.le_add_right _ _)) h).left
  exact ⟨allowed (atStage d v) l,determined _⟩

theorem reached {e : Nat} (g : CNF (e+1)) (q : Chance) (m : Program)
    (l : fitsAddress q g) (b : Bits) (enough : coinBudget q m (instanceAt q g) ≤ b.length)
    (i : Nat) (a : i < stageCap q (instanceAt q g)) (r : Bank) (coins : Bits) :
    let d := instanceAt q g
    let v := before q m d i b
    let x := atStage d v
    run producer (pack (incoming g v [false] r)) coins = (true,pack (staged g v (prefixTape x) r)) ∧
    correctCut x ∧ (cmp x).next = lengthID e ∧
    gatesFor x = initialPart e v.snd ++ remainder x := by
  let d := instanceAt q g
  let v := before q m d i b
  let x := atStage d v
  have h := (sampleRoom g q m l b enough i a).right.left
  exact ⟨startsStage g q v r coins,correctStage h,(comparatorNames x).left,splitAt x⟩
#print axioms correctStage
#print axioms reached
end SatReview.Gen.Hist.VM.Start
