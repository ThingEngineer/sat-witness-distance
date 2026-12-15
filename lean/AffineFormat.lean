import AffineFront
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def payload (x : Bits) := unframe (tailBody x) []
def source (x : Bits) := prependMarks (leading x) (payload x).snd
def randomBlock (x : Bits) := rev (payload x).fst []
def readTime (s : Nat) := 2*s+1+(3*s+2)+(2*s+1)+(3*s+1)+(2*s+1)

theorem frameBound (x y : Bits) :
    (unframe x y).fst.length ≤ x.length+y.length ∧ (unframe x y).snd.length ≤ x.length := by
  induction x using pairInduct generalizing y with
  | nil => exact ⟨Nat.le_add_left _ _,Nat.le_refl _⟩
  | singleton a =>
    cases a <;> exact ⟨Nat.le_add_left _ _,Nat.zero_le _⟩
  | cons a b x ih =>
    cases a with
    | false => exact ⟨Nat.le_add_left _ _,Nat.le_succ _⟩
    | true =>
      have e := ih (b::y)
      have l : x.length+(b::y).length ≤ (true::b::x).length+y.length := by
        rw [List.length_cons,List.length_cons,List.length_cons,Nat.succ_add,Nat.succ_add]
        exact Nat.le_succ _
      exact ⟨Nat.le_trans e.left l,Nat.le_trans e.right (Nat.le_add_right x.length 2)⟩

theorem headBound (x : Bits) : leading x+(tailBody x).length ≤ x.length := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons a x ih =>
    cases a with
    | false =>
      rw [show leading (false::x) = 0 from rfl,Nat.zero_add]
      exact Nat.le_succ _
    | true =>
      rw [leading,Nat.succ_add]
      exact Nat.succ_le_succ ih

theorem prependLaw (j : Nat) (x : Bits) :
    j ≤ leading (prependMarks j x) ∧ (prependMarks j x).length = j+x.length := by
  have e : leading (prependMarks j x) = j+leading x ∧
      (prependMarks j x).length = j+x.length := by
    induction j generalizing x with
    | zero => rw [Nat.zero_add,Nat.zero_add]; exact ⟨rfl,rfl⟩
    | succ j ih =>
      rw [prependMarks,(ih _).left,(ih _).right,leading,List.length_cons,
        Nat.succ_add,Nat.succ_add]
      exact ⟨rfl,rfl⟩
  exact ⟨by rw [e.left]; exact Nat.le_add_right _ _,e.right⟩

theorem readBounds (x : Bits) :
    leading x ≤ leading (source x) ∧ (source x).length ≤ x.length ∧
    (payload x).fst.length ≤ x.length ∧ (randomBlock x).length ≤ x.length := by
  have a := frameBound (tailBody x) []
  have b : (payload x).fst.length ≤ x.length := Nat.le_trans a.left (tailShort x)
  have c := prependLaw (leading x) (payload x).snd
  have d : (source x).length ≤ x.length := by
    unfold source
    rw [c.right]
    exact Nat.le_trans (Nat.add_le_add_left a.right _) (headBound x)
  refine ⟨c.left,d,b,?_⟩
  rw [randomBlock,revLen,List.length_nil,Nat.add_zero]
  exact b
#print axioms frameBound
#print axioms headBound
#print axioms prependLaw
#print axioms readBounds
end SatReview.Gen.Hist.VM.Aff
