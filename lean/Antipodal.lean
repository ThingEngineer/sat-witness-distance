import FlipRank
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {a : Env}

theorem pairDigits (o : LayoutOK d) (k : Nat) (h : preserve (asBit (2*k)) a d.r) :
    preserve (asBit (2*k+1)) (switch d a) d.r := by
  have l := lowParts false k
  have r := lowParts true k
  have el : bit false+2*k = 2*k := Nat.zero_add _
  have er : bit true+2*k = 2*k+1 := Nat.add_comm 1 _
  rw [el] at l
  rw [er] at r
  intro j hj
  cases j with
  | zero =>
    rw [switchZero,h 0 o.pos]
    unfold asBit
    rw [l.right,r.right]
    rfl
  | succ j =>
    have e : switch d a (j+1) = a (j+1) := by
      unfold switch
      rw [if_neg (Nat.succ_ne_zero _),if_pos (Nat.lt_of_lt_of_le hj (Nat.le_trans o.fits (cutBound d)))]
    rw [e,h _ hj]
    unfold asBit digit
    rw [shiftSplit,shiftSplit (2*k+1),l.left,r.left]

theorem pairSlot (d : Input) (a : Env) (z : Bool) (x : Wire) :
    slotLoss a (cutoff d) z x + slotLoss (switch d a) (cutoff d) z x = 2 := by
  have b (v : Bool) : 2*bit (xor2 z v) + 2*bit (xor2 z (!v)) = 2 := by
    cases z <;> cases v <;> rfl
  unfold slotLoss
  rw [switchZero]
  cases x.plain with
  | true => rfl
  | false =>
    cases decEq x.id 0 with
    | isTrue h => rw [if_pos h,if_pos h]; exact b _
    | isFalse no =>
      rw [if_neg no,if_neg no]
      cases Nat.lt_or_ge x.id (cutoff d) with
      | inl e => rw [if_pos e,if_pos e]; exact b _
      | inr e =>
        have n := fun lt => Nat.not_le_of_gt lt e
        rw [if_neg n,if_neg n,switchHigh d a _ e]
        exact b _

theorem pairSum (f g : Nat → Nat) (n : Nat) (h : ∀ i, f i + g i = 2) :
    sumFirst f n + sumFirst g n = n+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFirst,sumFirst,swapPair,ih,h,Nat.succ_add,Nat.add_succ]
    rfl

theorem pairedLoss (o : LayoutOK d) (z : Word (owners d).length) (k : Nat) :
    cachedLoss d z (2*k) + cachedLoss d z (2*k+1) = (owners d).length + (owners d).length := by
  cases cachedCorrect o z (2*k) with
  | intro a ha =>
    have p : predicts d z (2*k+1) (reducedLoss d z (switch d a)) :=
      ⟨_,pairDigits o k ha.left,backFlip o ha.right.left,rfl⟩
    rw [predictionUnique o (cachedCorrect o z _) p,← ha.right.right]
    exact pairSum _ _ _ (fun _ => pairSlot d a _ _)

#print axioms pairDigits
#print axioms pairSlot
#print axioms pairSum
#print axioms pairedLoss
end SatReview.Gen.Hist
