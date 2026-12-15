import AffineStorage
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def transducer (P : Listing) (k : Nat) (d : Clock) : Program :=
  ⟨returned k P,outputClock k d⟩

theorem outputBound {s i j : Nat} (k : Nat) (d : Clock)
    (u : i ≤ ceiling k s (d.bound s)) (v : j ≤ ceiling k s (d.bound s)) :
    runtime k s (d.bound s) + ejectTime i j + 1 ≤ (outputClock k d).bound s := by
  have p := Nat.succ_pos s
  have m := spanBound k d s
  have t := atDegree p (atUnit (Nat.le_succ s)) (positiveBounds d.power).left
  have one := atConst p 1 (positiveDegree d.power)
  have a := atPlus (atPlus (atPlus (atFactor 2 t) one) (atConst p (k+1) _))
    (atPlus (atFactor 3 t) one)
  have f := atPlus (atPlus m (atConst p 2 _)) m
  have w : PolyAt (s+1) d.factor d.power (d.bound s) := Nat.le_refl _
  have y : PolyAt (s+1) (capFactor k d) (positiveDegree d.power) i := Nat.le_trans u m
  have z : PolyAt (s+1) (capFactor k d) (positiveDegree d.power) j := Nat.le_trans v m
  have e := atPlus (atPlus (atPlus (atFactor 3 y) one) (atPlus z one)) (atPlus (atFactor 2 y) one)
  have l := Nat.le_add_right (positiveDegree d.power) d.power
  exact atPlus (atPlus (atPlus (atDegree p a l) (atTimes f w)) (atDegree p e l)) (atDegree p one l)

theorem rawResult {P : Listing} {k : Nat} {d : Clock} {x y : Bits} {r : Bank}
    (h : Route P (initial k x) (d.bound x.length) ⟨P.length,y::r⟩) (b : Bits) :
    run (transducer P k d) x b = (true,y) := by
  have g : distance (y::r) ≤ ceiling k x.length (d.bound x.length) := routeSize h
  have a := storage y r
  have z := outputBound k d (Nat.le_trans a.left g) (Nat.le_trans a.right g)
  cases returnedPath k P x y r _ h with
  | intro t u =>
    have l : t+1 ≤ fuel (transducer P k d) x :=
      Nat.le_trans (Nat.add_le_add_right u.left 1) z
    cases Nat.le.dest l with
    | intro v eq =>
      rw [Nat.add_assoc] at eq
      unfold run
      rw [← eq]
      have e := runPath u.right (1+v) b
      exact e.trans (haltExec (s:=⟨address k P P.length+8,y,[]⟩)
        (ejectLoaded k P 8 (.stop true) rfl) _ (Nat.le_add_right _ _) _)

theorem convertsProgram {P : Listing} {k : Nat} {d : Clock} {F : Bits → Bits}
    (h : Converts P k d F) (x b : Bits) :
    run (transducer P k d) x b = (true,F x) := by
  cases h x with
  | intro r e => exact rawResult (d:=d) (r:=[]::[]::[]::r) e b
#print axioms outputBound
#print axioms rawResult
#print axioms convertsProgram
end SatReview.Gen.Hist.VM.Aff
