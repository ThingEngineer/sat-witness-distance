import Thirteen
namespace SatReview.Gen.Hist
open Names
def votes (d : Input) (z : Word (owners d).length) (k : Nat) (b : Bool) :=
  sumFirst (fun i =>
    byId k ((owners d).getD i R) * bit (extend _ z i == b)) (owners d).length

def magnitudeW (d : Input) (z : Word (owners d).length) (k : Nat) :=
  delta (votes d z k true) (votes d z k false)

theorem totalVotes (d : Input) (z : Word (owners d).length) (k : Nat) :
    votes d z k true + votes d z k false = copies d k := by
  unfold votes copies
  rw [← addSums,← indexed]
  apply sumCongr
  intro i _
  rw [← Nat.mul_add]
  cases extend (owners d).length z i <;> exact Nat.mul_one _

theorem deltaDecomp (x y : Nat) :
    ∃ a, 2*a+delta x y = x+y := by
  have eq {i j : Nat} (le : i ≤ j) : 2*i+(j-i) = i+j := by
    rw [Nat.succ_mul 1,Nat.one_mul,Nat.add_assoc,widthSplit le]
  unfold delta
  cases Nat.lt_or_ge y x with
  | inr le => rw [if_pos le];exact ⟨x,eq le⟩
  | inl lt => rw [if_neg (Nat.not_le_of_gt lt),Nat.add_comm x y];exact ⟨y,eq (Nat.le_of_lt lt)⟩

theorem oddDelta {x y : Nat} (h : x+y = 13) :
    1 ≤ delta x y ∧ delta x y ≤ 13 ∧ delta x y % 2 = 1 := by
  cases deltaDecomp x y with
  | intro a e =>
    let v := delta x y
    have le : v ≤ 13 := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (e.trans h))
    have t := qrDecomp v 2
    rw [Nat.add_comm] at t
    have u : 2*(a+v/2)+v%2 = 13 := by
      rw [Nat.mul_add,Nat.add_assoc,t]
      exact e.trans h
    have odd : v%2 = 1 :=
      (qrUnique (q:=6) (t:=1) (Nat.mod_lt v (Nat.zero_lt_succ 1)) (Nat.lt_succ_self 1) u).right
    have lo : 1 ≤ v := Nat.le_trans (Nat.le_of_eq odd.symm)
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq t))
    exact ⟨lo,le,odd⟩

theorem terminalWeight (d : Input) (z : Word (owners d).length) (k : Nat) (h : terminal d k) :
    votes d z k true + votes d z k false = 13 ∧
    1 ≤ magnitudeW d z k ∧ magnitudeW d z k ≤ 13 ∧ magnitudeW d z k % 2 = 1 := by
  have e := (totalVotes d z k).trans (thirteen d k h)
  exact ⟨e,oddDelta e⟩

theorem allOutputs (d : Input) (z : Word (owners d).length) (j : Nat)
    (lt : j < (record d).value.length) :
    let k := ((record d).value.getD j root).id
    occ k (record d).rows = 6 ∧ copies d k = 13 ∧
    1 ≤ magnitudeW d z k ∧ magnitudeW d z k ≤ 13 ∧ magnitudeW d z k % 2 = 1 := by
  have t := outputHit _ j lt
  exact ⟨(sixRecord d _ t).right.right.right,thirteen d _ t,(terminalWeight d z _ t).right⟩

#print axioms totalVotes
#print axioms deltaDecomp
#print axioms oddDelta
#print axioms terminalWeight
#print axioms allOutputs
end SatReview.Gen.Hist
