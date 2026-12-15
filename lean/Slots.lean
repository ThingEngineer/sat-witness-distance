import Compiler
namespace SatReview.Gen

-- A position owns the logical signal written there. The polarity is
-- carried into its external clause, never into an equality clause.
def slots : Rows → Bus → Bus
  | [], tail => tail
  | c :: cs, tail => c.x :: c.y :: c.z :: c.x :: c.y :: c.z :: slots cs tail

def count : Bus → Nat
  | [] => 0
  | x :: xs => bit x.plain + count xs

theorem sixFees (x y z : Wire) (n : Nat) :
    bit x.plain + (bit y.plain + (bit z.plain +
    (bit x.plain + (bit y.plain + (bit z.plain + n))))) =
    (fee x + fee y + fee z) + n := by
  unfold fee
  cases x.plain <;> cases y.plain <;> cases z.plain <;>
    repeat rw [← Nat.add_assoc]
  all_goals rfl

theorem slotCount (rs : Rows) (tail : Bus) :
    count (slots rs tail) = cost rs + count tail := by
  induction rs with
  | nil => exact (Nat.zero_add _).symm
  | cons c cs ih =>
    rw [slots,count,count,count,count,count,count,sixFees,ih,cost,← Nat.add_assoc _ (cost cs)]

theorem slotLength (rs : Rows) (tail : Bus) :
    (slots rs tail).length = 6*rs.length + tail.length := by
  induction rs with
  | nil => exact (Nat.zero_add _).symm
  | cons c cs ih =>
    rw [slots,List.length_cons,List.length_cons,List.length_cons,List.length_cons,
        List.length_cons,List.length_cons,ih,List.length_cons,Nat.mul_succ,
        Nat.add_right_comm _ 6 tail.length]

def odd : Signals → Bool
  | [] => false
  | _ :: xs => !odd xs

def sigma (ts : Signals) := bit (!odd ts)
def spares (ts : Signals) : Bus :=
  ts.map liftA ++ (if odd ts then [] else [R])

theorem sparesCount (ts : Signals) : count (spares ts) = 0 := by
  have zero (xs : Signals) (ys : Bus) : count (xs.map liftA ++ ys) = count ys := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have a : count ((x :: xs).map liftA ++ ys) = 0 + count (xs.map liftA ++ ys) := rfl
      rw [a,Nat.zero_add,ih]
  unfold spares
  rw [zero]
  cases odd ts <;> rfl

theorem sparesLength (ts : Signals) : (spares ts).length = ts.length + sigma ts := by
  have len (xs : Signals) (ys : Bus) : (xs.map liftA ++ ys).length = xs.length + ys.length := by
    induction xs with
    | nil => exact (Nat.zero_add _).symm
    | cons x xs ih =>
      have a : ((x :: xs).map liftA ++ ys).length = (xs.map liftA ++ ys).length + 1 := rfl
      rw [a,ih,List.length_cons,Nat.succ_add]
  unfold spares sigma
  rw [len]
  cases odd ts <;> rfl

theorem parity (ts : Signals) : ∃ k, ts.length = k+k+bit (odd ts) := by
  induction ts with
  | nil => exact ⟨0,rfl⟩
  | cons x xs ih =>
    cases ih with
    | intro k h =>
      rw [List.length_cons,h,odd]
      cases odd xs with
      | false => exact ⟨k,rfl⟩
      | true =>
        refine ⟨k+1,?_⟩
        rw [Nat.succ_add]
        rfl

theorem oddSlots (rs : Rows) (ts : Signals) :
    ∃ k, (slots rs (spares ts)).length = k+k+1 := by
  rw [slotLength,sparesLength]
  have hs : ∃ k, ts.length + sigma ts = k+k+1 := by
    cases parity ts with
    | intro k h =>
      unfold sigma
      rw [h]
      cases odd ts <;> exact ⟨k,rfl⟩
  cases hs with
  | intro k hk =>
    refine ⟨3*rs.length+k,?_⟩
    rw [hk,Rank.addProduct 3 3 rs.length,Emit.pairAdd,← Nat.add_assoc]

def record (d : Input) := compile d 1
def owners (d : Input) := slots (record d).rows (spares (record d).value)

theorem measured (d : Input) : count (owners d) = cost (record d).rows := by
  unfold owners
  rw [slotCount,sparesCount,Nat.add_zero]

theorem ordinaryPhysical (d : Input) :
    count (owners d) ≤ ordinary d.n d.w d.source.length d.maps.length d.r := by
  rw [measured]
  exact logicalBound d 1

theorem ordinaryCeiling (d : Input) (S : Nat)
    (hw : d.w ≤ S) (hm : d.source.length ≤ S) (hr : d.r ≤ S) :
    count (owners d) ≤ 876*((d.maps.length+1)*(S*S)) := by
  have hn := Nat.le_trans (Nat.le_add_right (d.n+1) 1) hw
  have hs := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le d.n)) hn
  exact Nat.le_trans (ordinaryPhysical d)
    (ordinaryBound d.n d.w d.source.length d.maps.length d.r S hn hw hm hr hs)

theorem budgetWithTreeAllowance (d : Input) (S : Nat)
    (hw : d.w ≤ S) (hm : d.source.length ≤ S) (hr : d.r ≤ S) :
    count (owners d) + deviation d.maps.length d.r ≤
      1260*((d.maps.length+1)*(S*(S*S))) := by
  have hn := Nat.le_trans (Nat.le_add_right (d.n+1) 1) hw
  have hs := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le d.n)) hn
  exact Nat.le_trans (Nat.add_le_add_right (ordinaryPhysical d) _)
    (errorBudget d.n d.w d.source.length d.maps.length d.r S hn hw hm hr hs)

#print axioms sixFees
#print axioms slotCount
#print axioms slotLength
#print axioms sparesCount
#print axioms sparesLength
#print axioms parity
#print axioms oddSlots
#print axioms measured
#print axioms ordinaryPhysical
#print axioms ordinaryCeiling
#print axioms budgetWithTreeAllowance
end SatReview.Gen

