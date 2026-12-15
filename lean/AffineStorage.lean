import AffineLink
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
theorem frameLength (x t : Bits) :
    (frame x t).length = 2*x.length+1+t.length := by
  induction x with
  | nil => rw [Nat.add_comm _ t.length]; rfl
  | cons v x ih =>
    rw [frame,List.length_cons,List.length_cons,ih,List.length_cons,Nat.mul_succ,
      Nat.succ_add,Nat.succ_add,Nat.succ_add,Nat.succ_add]

theorem packBound (r : Bank) : (pack r).length ≤ distance r := by
  induction r with
  | nil => exact Nat.zero_le _
  | cons x r ih =>
    rw [pack,frameLength,distance]
    exact Nat.add_le_add (Nat.le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show 2 ≤ 4 by decide)) 1)
      (Nat.le_add_left _ _)) ih

theorem storage (y : Bits) (r : Bank) :
    y.length ≤ distance (y::r) ∧ (pack r).length ≤ distance (y::r) := by
  rw [distance]
  have e : y.length ≤ 4*y.length := by
    have l := Nat.mul_le_mul_right y.length (show 1 ≤ 4 by decide)
    rw [Nat.one_mul] at l
    exact l
  exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_trans e (Nat.le_succ _)) (Nat.le_add_left _ _))
    (Nat.le_add_right _ _),Nat.le_trans (packBound r) (Nat.le_add_left _ _)⟩

def capFactor (k : Nat) (d : Clock) := 6+distance (zeros k)+4*d.factor

def positiveDegree : Nat → Nat
  | 0 => 1
  | n+1 => n+1

theorem positiveBounds (n : Nat) : 1 ≤ positiveDegree n ∧ n ≤ positiveDegree n := by
  cases n with
  | zero => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | succ n => exact ⟨Nat.succ_pos _,Nat.le_refl _⟩

def outputClock (k : Nat) (d : Clock) : Clock :=
  let f := capFactor k d
  ⟨3+(k+1)+4+(f+2+f)*d.factor+(ejectTime f f)+1,positiveDegree d.power + d.power⟩

theorem spanBound (k : Nat) (d : Clock) (s : Nat) :
    PolyAt (s+1) (capFactor k d) (positiveDegree d.power) (ceiling k s (d.bound s)) := by
  have p := Nat.succ_pos s
  have t := atDegree p (atUnit (Nat.le_succ s)) ((positiveBounds d.power).left)
  have v : PolyAt (s+1) d.factor d.power (d.bound s) := Nat.le_refl _
  have a := atConst p 1 (positiveDegree d.power)
  have r := atPlus a (atPlus (atFactor 4 t) a)
  exact atPlus (atPlus r (atConst p (distance (zeros k)) _))
    (atFactor 4 (atDegree p v ((positiveBounds d.power).right)))
#print axioms frameLength
#print axioms packBound
#print axioms storage
#print axioms positiveBounds
#print axioms spanBound
end SatReview.Gen.Hist.VM.Aff
