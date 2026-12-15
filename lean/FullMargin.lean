import PhysicalScale
namespace SatReview.Gen.Hist
open Names
variable {s L h e : Nat} {b : Block} {base : Input} {α : Exponent}

theorem actualSize (r : SizedBlock b s L) (hp : 0 < h) (p : 20 ≤ s) (lp : 18 ≤ L)
    (u : Ready base (repeated b h) ((2^s)^h)) :
    sizeFits base ((2^s)^h) L := by
  intro _ q v lt _
  have a := readyReach u v
  have g := scaleLower p hp
  have pos := Nat.lt_of_lt_of_le (show 0 < 1048576 from by decide) g
  have fit := Nat.le_trans a.fit (Nat.le_trans (Nat.le_add_right q.n 2) a.word)
  have w : b.width ≤ q.r := by
    rw [a.rank,pairLength,(repeatShape b h).right.right]
    have l := Nat.mul_le_mul_left b.width hp
    rw [Nat.mul_one] at l
    exact Nat.le_trans l (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have z := axisScale r hp (Nat.lt_of_lt_of_le (by decide) p)
    (Nat.le_trans (by decide) lp) (Nat.le_trans w fit)
  have t := periodScale r h
  rw [← a.rank] at t
  have m := mapCount (Nat.le_trans (Nat.le_add_right base.n 2) u.word) lt
  have f := frontScale pos a.word fit a.clauses t m
  exact physicalScale g a.axis fit f z (repeatDimension r h)

theorem deterministicBeyond {g : CNF (e+1)} (r : SizedBlock b s L)
    (hp : 0 < h) (p : 20 ≤ s) (lp : 18 ≤ L) (f : exponentFits α L)
    (width : Width g) (fit : pairLength (repeated b h) ≤ e+1)
    (word : e+1+2 ≤ (2^s)^h) (clauses : g.length ≤ (2^s)^h)
    (m : Program) (ok : correctOn m (Beyond α)) :
    wideResult ((2^s)^h) L (startInput g (repeated b h)) g m :=
  scheduledBeyond r hp p lp f width fit word clauses
    (actualSize r hp p lp (startReady fit word clauses)) m ok

theorem beyondFamily (α : Exponent) :
    ∃ s L b, 20 ≤ s ∧ 18 ≤ L ∧ SizedBlock b s L ∧ exponentFits α L ∧
      ∀ h e, 0 < h → pairLength (repeated b h) ≤ e+1 →
        ∀ g : CNF (e+1), Width g → e+1+2 ≤ (2^s)^h → g.length ≤ (2^s)^h →
        ∀ m, correctOn m (Beyond α) →
          wideResult ((2^s)^h) L (startInput g (repeated b h)) g m := by
  let L := 18+(16*α.a+4*α.b)
  let s := 20+L
  have p : 20 ≤ s := Nat.le_add_right _ _
  have l : 18 ≤ L := Nat.le_add_right _ _
  have f := chooseExponent α l (Nat.le_add_left _ _)
  cases sizedBlock p (show L ≤ s from Nat.le_add_left _ _) with
  | intro b u =>
    exact ⟨s,L,b,p,l,u.left,f,fun _ _ hp w _ width a c m ok =>
      deterministicBeyond u.left hp p l f width w a c m ok⟩

#print axioms actualSize
#print axioms deterministicBeyond
#print axioms beyondFamily
end SatReview.Gen.Hist
