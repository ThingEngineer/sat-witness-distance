import MeanUpper
namespace SatReview.Gen.Hist
open Names
def fair (P : Nat) (f : Nat → Bool) := 2*sumFirst (fun i => bit (f i)) P = P

theorem fairRead {P : Nat} {f : Nat → Bool} (h : fair P f) (w : Bool → Nat) :
    HalfMass (w true+w false) P (fun i => w (f i)) := by
  let a := fun i => bit (f i)
  let c := fun i => bit (!(f i))
  have e : sumFirst a P + sumFirst c P = P := by
    rw [← addSums]
    have q (b : Bool) : bit b + bit (!b) = 1 := by cases b <;> rfl
    exact (sumCongr _ (fun _ => 1) P (fun i _ => q (f i))).trans
      ((addConst 1 P).trans (Nat.mul_one _))
  have u : 2*sumFirst a P = P := h
  have v : sumFirst c P = sumFirst a P := by
    rw [twiceN] at u
    exact Rank.cancelEq (e.trans u.symm)
  have l (b : Bool) : w b = w true*bit b + w false*bit (!b) := by
    cases b with
    | false => exact ((Nat.zero_add _).symm.trans (congrArg (fun n => 0+n) (Nat.mul_one _).symm))
    | true => exact (Nat.mul_one _).symm
  have s := sumCongr (fun i => w (f i)) (fun i => w true*a i + w false*c i) P
    (fun i _ => l (f i))
  unfold HalfMass
  rw [s,addSums,scaleSum,scaleSum,v,Nat.mul_add,rotateProduct 2 (w true),
    rotateProduct 2 (w false),u,Nat.mul_comm _ P,Nat.mul_comm _ P,← Nat.mul_add]

theorem fairCell {P : Nat} {c r : Nat → Bool} (w : Bool → Nat)
    (h : fair P c) (k : fair P r) (a : Bool) :
    HalfMass (w true+w false) P (fun i => oppositeCount w (c i) a) ∧
    HalfMass (w true+w false) P (fun i => oppositeCount w a (r i)) := by
  have e : oppositeCount w true a + oppositeCount w false a = w true+w false := by
    cases a with
    | false => rfl
    | true => exact Nat.add_comm _ _
  have u : oppositeCount w a true + oppositeCount w a false = w true+w false := by
    cases a with
    | false => rfl
    | true => exact Nat.add_comm _ _
  have l := fairRead h (fun b => oppositeCount w b a)
  have v := fairRead k (oppositeCount w a)
  rw [e] at l
  rw [u] at v
  exact ⟨l,v⟩

#print axioms fairRead
#print axioms fairCell
end SatReview.Gen.Hist
