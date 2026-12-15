import CheckedTrial
namespace SatReview.Gen.Hist.Iso
open Names
variable {n : Nat} {q : Chance} {m : Program} {g : CNF n}
theorem winsTally (t : Nat) (r : Bits → Option (Word n)) :
    Tally t (fun b => ∃ v, r b = some v) (wins t r) :=
  tallyTransport t _ _ (fun b _ => foundIff (r b)) _
    (tallyBits (fun b => (r b).isSome) t)

theorem conditionalWins (ok : trusted q m) (w : Width g) (j : Nat) (a : Bits) :
    bit (isolated n j (indicator g) a) * (15*tapes (freshBits q m g j)) ≤
      16 * wins (freshBits q m g j) (recoverOn q m g j a) := by
  cases e : isolated n j (indicator g) a with
  | false => rw [show bit false = 0 from rfl,Nat.zero_mul]; exact Nat.zero_le _
  | true =>
    rw [show bit true = 1 from rfl,Nat.one_mul]
    have u := (ok _ _).right (encodeWidth w j a) (uniqueEncoding e)
    rw [exactCoins] at u
    cases u with
    | intro k h =>
      have t := tallyTransport _ _ _ (fun b _ => recoverLaw ok g j a b) _
        (tallyBits (fun b => (recoverOn q m g j a b).isSome) (freshBits q m g j))
      have v : k = wins (freshBits q m g j) (recoverOn q m g j a) :=
        tallyUnique _ _ _ _ h.left t
      rw [← v]
      exact h.right

structure Attempt (n : Nat) where
  cost : Nat
  run : Bits → Option (Word n)

def trial (q : Chance) (m : Program) (g : CNF n) (j : Nat) : Attempt n :=
  ⟨hashBits n j + freshBits q m g j,fun b =>
    recoverOn q m g j (b.take (hashBits n j)) (b.drop (hashBits n j))⟩

def safe (g : CNF n) (r : Attempt n) :=
  ∀ b v, r.run b = some v → Sat g v

theorem trialSafe (q : Chance) (m : Program) (g : CNF n) (j : Nat) : safe g (trial q m g j) :=
  fun _ v => checkedSound g _ v

theorem trialWins (q : Chance) (m : Program) (g : CNF n) (j : Nat) :
    wins (trial q m g j).cost (trial q m g j).run =
      coinTotal (hashBits n j) (fun a => wins (freshBits q m g j) (recoverOn q m g j a)) := by
  unfold wins trial
  dsimp only
  rw [coinSplit]
  apply coinEq
  intro a h
  apply coinEq
  intro b _
  dsimp only
  rw [(tapeParts a b _ h).left,(tapeParts a b _ h).right]
#print axioms winsTally
#print axioms conditionalWins
#print axioms trialSafe
#print axioms trialWins
end SatReview.Gen.Hist.Iso
