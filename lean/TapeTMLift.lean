import TapeTMSimulate
namespace SatReview.Gen.Hist.VM.TapeTM
open Names Iso Aff
def translate (m : Program) : Machine :=
  ⟨emit 0 m.code,⟨2*m.clock.factor,m.clock.power⟩⟩

theorem budget (m : Program) (x : Bits) :
    (translate m).clock.bound x.length = loc (fuel m x) := by
  rw [locEq,fuel,Clock.bound,translate,Clock.bound]
  exact Rank.reassoc _ _ _

theorem exactRun (m : Program) (x b : Bits) :
    result (translate m) x b = run m x (thin b) := by
  rw [result,budget]
  exact simulate m.code _ ⟨0,x,[]⟩ 0 0 b

theorem lengthThin (t : Nat) (b : Bits) (h : b.length = loc t) : (thin b).length = t := by
  induction t generalizing b with
  | zero => cases b with
    | nil => rfl
    | cons _ _ => cases h
  | succ t ih =>
    cases b with
    | nil => cases h
    | cons _ b =>
      cases b with
      | nil => cases h
      | cons _ b => exact congrArg Nat.succ (ih b (Nat.succ.inj (Nat.succ.inj h)))

theorem doubleCount (t : Nat) {E : Bits → Prop} {k : Nat} (h : Tally t E k) :
    Tally (loc t) (fun b => E (thin b)) (tapes t*k) := by
  induction t generalizing E k with
  | zero => rw [tapes,Nat.one_mul]; exact h
  | succ t ih =>
    rw [Tally] at h
    cases h with
    | intro a w =>
      cases w with
      | intro c e =>
        have u := ih e.left
        have v := ih e.right.left
        rw [loc,tapes,e.right.right,Rank.addProduct,Nat.mul_add]
        exact ⟨_,_,⟨_,_,u,v,rfl⟩,⟨_,_,u,v,rfl⟩,rfl⟩

theorem atLeast (t : Nat) {E : Bits → Prop} {a b : Nat} (h : AtLeast a b t E) :
    AtLeast a b (loc t) (fun w => E (thin w)) := by
  cases h with
  | intro k e =>
    refine ⟨_,doubleCount t e.left,?_⟩
    have l : tapes (loc t) = tapes t*tapes t := by
      rw [locEq,twiceN,tapeMul]
    rw [l,rotateProduct,rotateProduct b]
    exact Nat.mul_le_mul_left _ e.right
#print axioms budget
#print axioms exactRun
#print axioms lengthThin
#print axioms doubleCount
#print axioms atLeast
end SatReview.Gen.Hist.VM.TapeTM
