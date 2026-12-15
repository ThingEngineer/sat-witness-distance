import RestrictSize
namespace SatReview.Gen.Hist.VM.Restrict
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def endBank (n : Nat) (s : SelfReduce.Node) (k u : Nat) (z : Bits) (r : Bank) :=
  PrepareInput z (tally u) (unary n []) [] s.answer s.rest (Roster.ticks k) r

theorem decrease (n j : Nat) (s : SelfReduce.Node) (k u : Nat) (b : Bits) (r : Bank) :
    Flow.mass (hold n j s k u b r) ≤ Flow.mass (hold n (j+1) s k u b r) := by
  unfold hold stateBank PrepareInput Flow.mass arena
  repeat apply Attempt.smaller (Nat.le_refl _)
  exact Attempt.smaller (Nat.le_succ _) (Nat.le_refl _)

theorem outer (m : Program) {n L : Nat} (k u : Nat)
    (c : m.clock.bound (SelfReduce.space n L) ≤ u) (j : Nat) (s : SelfReduce.Node)
    (h : SelfReduce.Fits n L j s) (b z : Bits) (l : b.length = j*(k*u)) (r : Bank)
    {D : Nat} (w : Flow.mass (hold n j s k u (b++z) r) + j*gain n ≤ D) :
    Laps D 13 (Cascade.block (roundP m)) j (hold n j s k u (b++z) r)
      (endBank n (SelfReduce.search n (k*u) (BoostSAT.judge m u k) j s b) k u z r) := by
  induction j generalizing s b with
  | zero =>
    rw [Nat.zero_mul] at l
    cases b with
    | cons _ _ => cases l
    | nil =>
      exact Forge.done D _ [[],[],z,[],tally u,[],[],[],[],[],[],[],unary n []] []
        (s.answer::s.rest::Roster.ticks k::r)
  | succ j ih =>
    rw [Nat.succ_mul,Nat.add_comm] at l
    have p := SelfReduce.divide b (k*u) _ l
    have eq := (splitTape (k*u) b (by rw [l]; exact Nat.le_add_right _ _)).right
    have combine : b.take (k*u) ++ (b.drop (k*u) ++ z) = b++z := by rw [← catLaw,eq]
    have a := roundOk m k u h c (b.take (k*u)) (b.drop (k*u)++z) p.left r
    rw [combine] at a
    have t := decrease n j s k u (b++z) r
    rw [Nat.succ_mul,Nat.add_comm (j*gain n),← Nat.add_assoc] at w
    have d := Nat.le_trans t (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) w))
    let v := BoostSAT.judge m u k (SelfReduce.query n s) (b.take (k*u))
    have f := increase n j h.right.left s.answer s.rest k u (b.take (k*u)) (b.drop (k*u)++z) v r
    rw [combine] at f
    have g : s.left-1 = j := by rw [h.left]; rfl
    have e : Flow.mass (hold n j (SelfReduce.next s v) k u (b.drop (k*u)++z) r) ≤
        Flow.mass (hold n j s k u (b++z) r) + gain n := by
      unfold hold SelfReduce.next
      dsimp only
      rw [g]
      exact f
    have o := Nat.le_trans (Nat.add_le_add_right (Nat.le_trans e (Nat.add_le_add_right t _)) _) w
    have q := ih _ (SelfReduce.nextFits h v) _ p.right o
    exact Forge.lap [[],[],b++z,[],tally u,[],[],[],[],[],[],[],unary n []] (unary j [])
      (s.answer::s.rest::Roster.ticks k::r) (Cascade.charge a d) q
#print axioms decrease
#print axioms outer
end SatReview.Gen.Hist.VM.Restrict
