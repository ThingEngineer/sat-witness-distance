import MeasureAdapter
namespace SatReview.Gen.Hist.VM.Resize
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def fit : Nat → Bits → Bits
  | 0,_ => []
  | n+1,x => readBit x 0 :: fit n (x.drop 1)

theorem length (n : Nat) (x : Bits) : (Resize.fit n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih _)

theorem bitAt (n : Nat) (x : Bits) (i : Nat) (l : i < n) :
    readBit (Resize.fit n x) i = readBit x i := by
  induction n generalizing i x with
  | zero => cases l
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have a := ih (x.drop 1) i (Nat.lt_of_succ_lt_succ l)
      cases x <;> exact a

theorem hamEq {n : Nat} (x : Bits) (w : Word n) :
    ham (SelfReduce.word n (Resize.fit n x)) w = ham (SelfReduce.word n x) w := by
  have eq (i : Nat) (l : i < n) :
      extend n (SelfReduce.word n (Resize.fit n x)) i = extend n (SelfReduce.word n x) i := by
    unfold extend
    rw [dif_pos l,dif_pos l]
    exact bitAt _ _ _ l
  have aux (a b c : Nat → Bool) (k : Nat)
      (e : ∀ j, j < k → a j = b j) : dist a c k = dist b c k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [dist,dist,e k (Nat.lt_succ_self _),ih (fun i l => e i (Nat.lt_trans l (Nat.lt_succ_self _)))]
  exact aux _ _ _ n eq

theorem closeEq {n : Nat} (g : CNF n) (x : Bits) (r : Radius) :
    Close r g (SelfReduce.word n (Resize.fit n x)) ↔ Close r g (SelfReduce.word n x) := by
  constructor
  · intro h
    cases h with
    | intro w e => exact ⟨w,e.left,by rw [← hamEq]; exact e.right⟩
  · intro h
    cases h with
    | intro w e => exact ⟨w,e.left,by rw [hamEq]; exact e.right⟩
#print axioms length
#print axioms bitAt
#print axioms hamEq
#print axioms closeEq
end SatReview.Gen.Hist.VM.Resize
