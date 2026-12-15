import DirectStep
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
def word (n i : Nat) := serialize n (asBit i)

theorem serialEq (n : Nat) (a b : Env) (h : ∀ i, i < n → a i = b i) :
    serialize n a = serialize n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [serialize,serialize,h 0 (Nat.zero_lt_succ _)]
    exact congrArg (List.cons (b 0)) (ih _ _ (fun i l => h (i+1) (Nat.succ_lt_succ l)))

theorem lowBit (v : Bool) (u : Nat) : digit (bit v+2*u) 0 = v := by
  have h : bit v < 2 := by cases v <;> decide
  have z := qrAt (Nat.zero_lt_succ 1) h (Nat.add_comm (2*u) (bit v))
  have e : digit (bit v+2*u) 0 = ((bit v+2*u)%2 == 1) := rfl
  rw [e,← z.right]
  cases v <;> rfl

theorem upperBits (v : Bool) (u i : Nat) :
    digit (bit v+2*u) (i+1) = digit u i := by
  rw [Nat.add_comm i,Nat.add_comm (bit v)]
  exact highDigit 1 u (bit v) i (by cases v <;> decide)

theorem canonical (w : Bits) : word w.length (val w) = w := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    unfold word asBit
    rw [List.length_cons,serialize,valCons,lowBit]
    exact congrArg (List.cons v)
      ((serialEq _ _ (digit (val w)) (fun i _ => upperBits v (val w) i)).trans ih)
#print axioms serialEq
#print axioms lowBit
#print axioms upperBits
#print axioms canonical
end SatReview.Gen.Hist.VM.Direct
