import BeyondScale
namespace SatReview.Gen.Hist
open Names
variable {s L h e : Nat} {b : Block} {base : Input} {α : Exponent}

theorem wideTest (r : SizedBlock b s L) (hp : 0 < h) (p : 20 ≤ s)
    (lp : 18 ≤ L) (f : exponentFits α L) (u : Ready base (repeated b h) ((2^s)^h))
    (size : sizeFits base ((2^s)^h) L) :
    TestedCriterion ((2^s)^h) (wideGap ((2^s)^h) L) (Beyond α) base := by
  intro a q v lt ask
  have z := scaleLower p hp
  have pos := Nat.lt_of_lt_of_le (show 0 < 1048576 from by decide) z
  have t := readySetup r hp p lp (readyReach u v)
  have m := largeSplit z lp
  have w := beyondSlack α f pos _ (size a q v lt ask)
  have c := Nat.add_le_add m.left (Nat.le_trans (errorHalf u z v lt) m.right)
  rw [← Nat.mul_add,← twiceN] at c
  refine ⟨⟨_,w,Nat.le_of_mul_le_mul_left c (by decide)⟩,repeated b h,repeated b h,
    t.pair,t.fits,t.width,t.testedX,t.testedY,t.dimension,t.equal,t.large,?_,t.scale⟩
  rw [repeatDimension r]
  exact largeSlack z lp

def wideResult (D L : Nat) (base : Input) (g : CNF base.n) (m : Program) :=
    let step := driver (cutoffLoss (wideGap D L))
    let last := finalState (D^10) step (answersOf m) base
    last.maps.length < cap (D^10) base ∧ last.limit < threshold base ∧
      ((∃ w, solve (D^10) step (answersOf m) base g = some w) ↔ Has g)

theorem scheduledBeyond {g : CNF (e+1)} (r : SizedBlock b s L)
    (hp : 0 < h) (p : 20 ≤ s) (lp : 18 ≤ L) (f : exponentFits α L)
    (width : Width g) (fit : pairLength (repeated b h) ≤ e+1)
    (word : e+1+2 ≤ (2^s)^h) (clauses : g.length ≤ (2^s)^h)
    (size : sizeFits (startInput g (repeated b h)) ((2^s)^h) L)
    (m : Program) (ok : correctOn m (Beyond α)) :
    wideResult ((2^s)^h) L (startInput g (repeated b h)) g m := by
  have u := startReady fit word clauses
  have v := readyLayout u (repeatTest r hp)
  exact netSearch (startLegal width fit) v rfl (powerPositive (powerPositive (powPos _) _) _)
    (wideTest r hp p lp f u size) m ok

#print axioms wideTest
#print axioms scheduledBeyond
end SatReview.Gen.Hist
