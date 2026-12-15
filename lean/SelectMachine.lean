import SelectCost
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def selector (L : Nat) := connect parser (decision L)
def choose (L : Nat) (y : Bits) := vote L (counts y).fst (counts y).snd
def start (h : Head) (r : Bank) := work h [] [] 0 0 ([]::r)

theorem selectCost (L : Nat) (y : Bits) :
    parseTime y.length + decisionTime (widthCap L ((counts y).fst+2+(counts y).snd)) ≤
        (selectClock L).bound y.length := by
  have p := Nat.succ_pos y.length
  have s := atUnit (Nat.le_succ y.length)
  have v := atConst p 1 1
  have a := atPlus (atConst p 2 1) (atPlus (atPlus (atFactor 4 s) v) (atPlus (atFactor 2 s) v))
  have t := widthBound L y
  have k := atFactor 791 (atTimes t t)
  have m (x : Nat) : x^2 = x*x := by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  have l := arithmeticCost (widthCap L ((counts y).fst+2+(counts y).snd))
  unfold PolyAt at l
  rw [m] at l
  have z := atPlus (atDegree p a (show 1 ≤ 2 by decide)) k
  exact Nat.le_trans (Nat.add_le_add_left l _) z

theorem selectRun (L : Nat) (h : Head) (r : Bank) :
    Runs (selector L) (start h r) ((selectClock L).bound h.y.length) (result h (choose L h.y) r) :=
  ((parseRun h r).thenRun (decisionRun h L (counts h.y).fst (counts h.y).snd _ r
    (Nat.le_refl _))).grow (selectCost L h.y)

theorem chooseExact {N : Nat} (g : CNF N) (L : Nat) :
    choose L (putCNF g []) = vote L N g.length := by
  rw [choose,countExact]

theorem selectExact {N : Nat} (g : CNF N) (L : Nat) (x b : Bits) (j : Nat) (r : Bank) :
    let h : Head := ⟨x,putCNF g [],b,tally j⟩
    Runs (selector L) (start h r) ((selectClock L).bound (putCNF g []).length)
      (result h (vote L N g.length) r) := by
  have e := selectRun L ⟨x,putCNF g [],b,tally j⟩ r
  dsimp only at e
  rw [chooseExact] at e
  exact e
#print axioms selectCost
#print axioms selectRun
#print axioms chooseExact
#print axioms selectExact
end SatReview.Gen.Hist.VM.Selector
