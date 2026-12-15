import DirectExact
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
-- The selector counts malformed packets too. Once the header is over,
-- no phase can increase the declared arity.
open Phase

theorem afterHeader (p : Phase) (y : Bits) (h : p ≠ head) : (Selector.count p y).fst = 0 := by
  induction y generalizing p with
  | nil => rfl
  | cons v y ih =>
    have a : next p v ≠ head := by
      cases p with
      | head => exact False.elim (h rfl)
      | _ => cases v <;> intro e <;> cases e
    have b : nv p v = 0 := by
      cases p with
      | head => exact False.elim (h rfl)
      | _ => cases v <;> rfl
    rw [Selector.count]
    dsimp only
    rw [b,ih _ a]

theorem arity (y : Bits) : (counts y).fst = leading y := by
  induction y with
  | nil => rfl
  | cons v y ih =>
    cases v with
    | false => exact afterHeader clause y (fun h => by cases h)
    | true => exact congrArg Nat.succ ih

def ceilingRanks (L s : Nat) := Walsh.periodCap ((s+2)^8) L

theorem guarded {L : Nat} {y : Bits} (a : Selector.choose L y = false) :
    2^leading y ≤ ceilingRanks L y.length := by
  let N := (counts y).fst
  let M := (counts y).snd
  have z : ¬ Walsh.addressBits (Walsh.dimension N M) L ≤ N := by
    intro h
    have e := (voteYes L N M h).symm.trans a
    cases e
  have t : N+M ≤ y.length := itemsBound head y
  have e : N+2+M ≤ y.length+2 := by
    rw [Nat.add_right_comm]
    exact Nat.add_le_add_right t _
  have l := Nat.mul_le_mul_left 4 (Walsh.triplesMono (Nat.succ_le_succ (powBaseLe e 8)))
  rw [← arity]
  exact Nat.le_trans (Walsh.directBound z).right
    (Nat.mul_le_mul_right 2 (powBaseLe (Nat.mul_le_mul l l) (square L)))

def ranksBudget (L : Nat) : Budget (ceilingRanks L) :=
  periodPolynomial ((Budget.size.add (Budget.fixed 2)).power 8) L
#print axioms afterHeader
#print axioms arity
#print axioms guarded
end SatReview.Gen.Hist.VM.Direct
