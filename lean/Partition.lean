import BucketCount
namespace SatReview.Gen.Hist
open Names
theorem hitSum (j n : Nat) :
    sumFirst (fun k => hit k j) n = if j < n then 1 else 0 := by
  induction n with
  | zero => rw [if_neg (Nat.not_lt_zero j)]; rfl
  | succ n ih =>
    rw [sumFirst,ih]
    cases Nat.lt_or_ge j n with
    | inl lt =>
      rw [if_pos lt,noHit _ _ (Nat.ne_of_lt lt),if_pos (Nat.lt_trans lt (Nat.lt_succ_self _))]
    | inr ge =>
      rw [if_neg (fun h => Nat.not_le_of_gt h ge)]
      cases Nat.lt_or_ge n j with
      | inl lt =>
        rw [noHit _ _ (Ne.symm (Nat.ne_of_lt lt)),if_neg (fun h => Nat.not_le_of_gt h lt)]
      | inr le =>
        have e := Nat.le_antisymm ge le
        rw [e,yesHit,if_pos (Nat.lt_succ_self _)]

def localCost (d : Input) (z : Word (owners d).length) (a : Env) (k : Nat) :=
  sumFirst (fun i =>
    let x := (owners d).getD i R
    byId k x * slotLoss a (cutoff d) (extend _ z i) x) (owners d).length

theorem partitionLoss (d : Input) (z : Word (owners d).length) (a : Env) :
    sumFirst (localCost d z a) (record d).next = reducedLoss d z a := by
  unfold localCost reducedLoss
  rw [transpose]
  apply sumCongr
  intro j hj
  let x := (owners d).getD j R
  let v := slotLoss a (cutoff d) (extend _ z j) x
  have p : sumFirst (fun k => hit k x.id * v) (record d).next = v := by
    rw [sumCongr _ (fun k => v * hit k x.id) _ (fun _ _ => Nat.mul_comm _ _),
      scaleSum,hitSum,if_pos (ownerRange d ⟨j,hj⟩),Nat.mul_one]
  exact p

variable {d : Input} {a b : Env} {k : Nat}
theorem sameCost (z : Word (owners d).length) (rootEq : a 0 = b 0)
    (h : cutoff d ≤ k → a k = b k) :
    localCost d z a k = localCost d z b k := by
  apply sumCongr
  intro j _
  have same (x : Wire) (u : Bool) :
      byId k x * slotLoss a (cutoff d) u x = byId k x * slotLoss b (cutoff d) u x := by
    cases decEq x.id k with
    | isFalse no =>
      unfold byId
      rw [noHit _ _ no,Nat.zero_mul,Nat.zero_mul]
    | isTrue eq =>
      unfold slotLoss
      rw [rootEq,eq]
      cases Nat.lt_or_ge k (cutoff d) with
      | inl lt => rw [if_pos lt,if_pos lt]
      | inr ge => rw [h ge]
  exact same _ _

theorem outputCost (z : Word (owners d).length) (a : Env) (t : terminal d k) :
    localCost d z a k = 2 * votes d z k (!(a k)) := by
  have ge := (sixRecord d k t).left
  have pos := Nat.lt_of_lt_of_le (rankScope d).right ge
  unfold votes
  rw [← scaleSum]
  apply sumCongr
  intro j hj
  let x := (owners d).getD j R
  have cost (u : Bool) :
      byId k x * slotLoss a (cutoff d) u x = 2*(byId k x * bit (u == !(a k))) := by
    unfold byId
    cases decEq x.id k with
    | isFalse no => rw [noHit _ _ no,Nat.zero_mul,Nat.zero_mul,Nat.mul_zero]
    | isTrue eq =>
      have e : x.plain = false := terminalTag d k t _ hj eq
      unfold slotLoss
      rw [e,eq,yesHit,if_neg (Ne.symm (Nat.ne_of_lt pos)),if_neg (fun l => Nat.not_le_of_gt l ge)]
      cases a k <;> cases u <;> rfl
  exact cost _

#print axioms hitSum
#print axioms partitionLoss
#print axioms sameCost
#print axioms outputCost
end SatReview.Gen.Hist
