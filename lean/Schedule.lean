import ScaleLoop
namespace SatReview.Gen.Hist
open Names
variable {D s L h : Nat} {b : Block} {base q : Input} {a : Answers} {p : Rule}

def pairLength (x : Axis) := 1+(bitsUsed x+bitsUsed x)

structure Ready (d : Input) (x : Axis) (D : Nat) : Prop where
  axis : d.axes = [(x,x)]
  rank : d.r = pairLength x
  fit : d.r ≤ d.n
  word : d.w ≤ D
  clauses : d.source.length ≤ D

theorem readyReach {x : Axis} (u : Ready base x D) (v : Reach p a base q) :
    Ready q x D := by
  induction v with
  | init => exact u
  | next _ _ ih => exact ⟨ih.axis,ih.rank,ih.fit,ih.word,ih.clauses⟩

theorem readyLayout {x : Axis} (u : Ready q x D) (t : testedAxis x) : LayoutOK q := by
  have v := (axisTests t).right.left
  have g : 0 < q.r := by rw [u.rank,pairLength,Nat.add_comm]; exact Nat.zero_lt_succ _
  refine ⟨?_,g,u.fit⟩
  rw [u.axis,u.rank,pairLength]
  refine ⟨⟨⟨v,v⟩,True.intro⟩,?_⟩
  rw [Rank.subtractPrefix]
  exact Nat.le_refl _

theorem readySetup (r : SizedBlock b s L) (hp : 0 < h) (p : 20 ≤ s) (lp : 18 ≤ L)
    (u : Ready q (repeated b h) ((2^s)^h)) :
    TestedSetup q (repeated b h) (repeated b h) ((2^s)^h) (((2^s)^h)^15) := by
  have t := repeatTest r hp
  have g := scaleLower p hp
  have pos := Nat.lt_of_lt_of_le (show 0 < 1048576 from by decide) g
  refine ⟨u.axis,u.fit,u.rank,t,t,?_,rfl,?_,?_,constantScale p h b⟩
  · rw [repeatDimension r]
    exact powerPositive pos _
  · exact Nat.le_trans (show 512 ≤ 1048576^2 from by decide)
      (Nat.pow_le_pow_of_le_left g _)
  · rw [repeatDimension r]
    exact scaleSlack g lp

theorem errorHalf {x : Axis} (r : Ready base x D) (b : 1048576 ≤ D) (v : Reach p a base q)
    (lt : q.maps.length < cap (D^10) base) : 2*errorCap q ≤ D^15 := by
  have u := readyReach r v
  have le : q.r ≤ D := Nat.le_trans u.fit (Nat.le_trans (Nat.le_add_right q.n 2) u.word)
  have e := budgetWithTreeAllowance q D u.word u.clauses le
  have g := Nat.mul_le_mul_left 1260 (Nat.mul_le_mul_right (D*(D*D)) lt)
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans e g))
    (totalMargin b (Nat.le_trans (Nat.le_add_right base.n 2) r.word))

def constantGap (D : Nat) : Input → Nat := fun _ => D^15

def marginFits (base : Input) (D : Nat) (r : Radius) :=
  ∀ a q, Reach (driver (cutoffLoss (constantGap D))) a base q →
    q.maps.length < cap (D^10) base → threshold q ≤ q.limit →
    ∃ t, slackEnough r (owners q).length t ∧ 2*t ≤ D^15

theorem readyTest {radius : Radius} (r : SizedBlock b s L) (hp : 0 < h)
    (p : 20 ≤ s) (lp : 18 ≤ L) (u : Ready base (repeated b h) ((2^s)^h))
    (m : marginFits base ((2^s)^h) radius) :
    TestedCriterion ((2^s)^h) (constantGap ((2^s)^h)) radius base := by
  intro a q v lt ask
  refine ⟨?_,_,_,readySetup r hp p lp (readyReach u v)⟩
  cases m a q v lt ask with
  | intro t g =>
    have z := Nat.add_le_add g.right (errorHalf u (scaleLower p hp) v lt)
    rw [← Nat.mul_add,← twiceN] at z
    exact ⟨t,g.left,Nat.le_of_mul_le_mul_left z (by decide)⟩

#print axioms readyReach
#print axioms readyLayout
#print axioms readySetup
#print axioms errorHalf
#print axioms readyTest
end SatReview.Gen.Hist
