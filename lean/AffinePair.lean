import AffineRow
namespace SatReview.Gen.Hist.Iso
open Names
variable {n : Nat} {a c : Assignment}
theorem fairCollision (h : ¬ agree n a c) :
    2*coinTotal n (collision n a c) = tapes n := by
  induction n with
  | zero => exact False.elim (h (fun _ l => False.elim (Nat.not_lt_zero _ l)))
  | succ n ih =>
    rw [coinTotal,← coinAdd,tapes]
    cases decEq (a n) (c n) with
    | isTrue e =>
      have u : ¬ agree n a c := by
        intro t
        apply h
        intro i l
        cases Nat.lt_or_ge i n with
        | inl v => exact t i v
        | inr v => rw [Nat.le_antisymm (Nat.le_of_lt_succ l) v]; exact e
      rw [coinEq _ _ (fun b => 2*collision n a c b)
        (fun b _ => (splitCollision n a c b).trans (if_pos e)),coinScale,ih u,twiceN]
    | isFalse e =>
      rw [coinEq _ _ (fun _ => 1) (fun b _ => (splitCollision n a c b).trans (if_neg e)),
        coinConst,Nat.one_mul,twiceN]

theorem jointRow (h : ¬ agree n a c) :
    4*coinTotal (n+1) (fun b => bit (row n a b)*bit (row n c b)) = tapes (n+1) := by
  have e (p q : Bool) :
      bit (p == false)*bit (q == false) + bit (p == true)*bit (q == true) = bit (p == q) := by
    cases p <;> cases q <;> rfl
  rw [coinTotal,← coinAdd,coinEq n (fun b => bit (row n a (false::b))*bit (row n c (false::b)) +
        bit (row n a (true::b))*bit (row n c (true::b))) (collision n a c) (fun b _ => e (dot n b a) (dot n b c)),
    tapes,← twiceN,← fairCollision h,← Rank.reassoc]

def hashBits (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => n+1+hashBits n j

def passes (n : Nat) : Nat → Bits → Assignment → Bool
  | 0,_,_ => true
  | j+1,b,x => row n x (b.take (n+1)) && passes n j (b.drop (n+1)) x

theorem passLocal (h : agree n a c) (j : Nat) (b : Bits) :
    passes n j b a = passes n j b c := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih => rw [passes,passes,rowLocal h,ih]

theorem hashLength (n j : Nat) : hashBits n j = (n+1)*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [hashBits,ih,Nat.mul_succ,Nat.add_comm]
#print axioms fairCollision
#print axioms jointRow
#print axioms passLocal
#print axioms hashLength
end SatReview.Gen.Hist.Iso
