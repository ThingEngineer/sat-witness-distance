import AffineProject
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def projection (n : Nat) : Reply → Reply
  | .miss z => .miss z
  | .hit w => .hit (w.take n)

theorem prefixSerial (n k : Nat) (a b : Nat → Bool) (l : n ≤ k)
    (g : ∀ i, i < n → a i = b i) :
    (serialize k a).take n = serialize n b := by
  induction n generalizing k a b with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => cases l
    | succ k =>
      have t := ih k (fun i => a (i+1)) (fun i => b (i+1)) (Nat.le_of_succ_le_succ l)
        (fun i h => g (i+1) (Nat.succ_lt_succ h))
      rw [serialize,serialize,List.take,g 0 (Nat.succ_pos _),t]

theorem trimSerial {n k : Nat} (v : Word k) (l : n ≤ k) :
    (serialize k (extend k v)).take n = serialize n (extend n (trimWord n v)) := by
  apply prefixSerial n k _ _ l
  intro i h
  unfold extend
  rw [dif_pos h]
  rfl

-- Safety is independent of the promised success probability.
theorem answerSound (q : Chance) (m : Program) (n : Nat) (g : CNF n)
    (b : Bits) (v : Word n) (h : Walsh.uniformWitness q m n g b = some v) : Sat g v := by
  cases n with
  | zero => exact Walsh.emptyResultSound g v h
  | succ n =>
    rw [Walsh.uniformWitness] at h
    dsimp only at h
    unfold Walsh.recover at h
    cases Nat.lt_or_ge (n+1) (Walsh.addressBits (Walsh.dimension (n+1) g.length) (Walsh.sideLength q)) with
    | inl u =>
      rw [if_neg (Nat.not_le_of_gt u)] at h
      exact Walsh.directSound g v h
    | inr u =>
      rw [if_pos u] at h
      exact witnessChecked (base:=Walsh.instanceFor g (Walsh.dimension (n+1) g.length)
        (Walsh.sideLength q)) (g:=g) b v h

theorem answerExact {n : Nat} (q : Chance) (m : Program) (g : CNF n)
    (J : Nat) (a b z : Bits) :
    projection n (asReply z (Walsh.uniformWitness q m (vars n J) (encode g J a) b)) =
      asReply z (recoverOn q m g J a b) := by
  unfold recoverOn
  cases e : Walsh.uniformWitness q m (vars n J) (encode g J a) b with
  | none => rfl
  | some v =>
    rw [keepProjection (answerSound q m _ _ b v e)]
    exact congrArg Reply.hit (trimSerial v (grows n J))
#print axioms prefixSerial
#print axioms trimSerial
#print axioms answerSound
#print axioms answerExact
end SatReview.Gen.Hist.VM.Aff
