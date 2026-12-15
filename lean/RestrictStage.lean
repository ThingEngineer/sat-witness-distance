import RestrictCommit
namespace SatReview.Gen.Hist.VM.Restrict
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def roundP (m : Program) := Flow.join Prepare (Flow.join (Attempt.judgeP m) commitP)
def hold (n j : Nat) (s : SelfReduce.Node) (k u : Nat) (b : Bits) (r : Bank) :=
  stateBank n j s.answer s.rest k u b r

theorem prepareStep (n j : Nat) (s : SelfReduce.Node) (k u : Nat) (b : Bits) (r : Bank)
    (e : s.left = j+1) :
    Executes Prepare (hold n j s k u b r)
      (Attempt.loopBank (SelfReduce.query n s) b u false k (tailBank n j s.answer s.rest k r)) := by
  have h := PrepareOk b (tally u) (unary n []) (unary j []) s.answer s.rest (Roster.ticks k) r
  rw [front,front] at h
  unfold SelfReduce.query
  rw [e]
  exact h

theorem roundOk (m : Program) {n j L : Nat} {s : SelfReduce.Node} (k u : Nat)
    (h : SelfReduce.Fits n L (j+1) s) (c : m.clock.bound (SelfReduce.space n L) ≤ u)
    (b z : Bits) (l : b.length = k*u) (r : Bank) :
    Executes (roundP m) (hold n j s k u (b++z) r)
      (hold n j (SelfReduce.step n (BoostSAT.judge m u k) s b) k u z r) := by
  let x := SelfReduce.query n s
  have e : fuel m x ≤ u := Nat.le_trans (monotoneClock _ (SelfReduce.queryFits h)) c
  have f := prepareStep n j s k u (b++z) r h.left
  have a := Attempt.judgeOk m x u e k b z (tailBank n j s.answer s.rest k r) l
  have w := commitOk n j s.answer s.rest k u x z (BoostSAT.judge m u k x b) r
  have g : s.left-1 = j := by rw [h.left]; rfl
  unfold hold SelfReduce.step SelfReduce.next
  dsimp only
  rw [g]
  exact Flow.link f (Flow.link a w)
#print axioms prepareStep
#print axioms roundOk
end SatReview.Gen.Hist.VM.Restrict
