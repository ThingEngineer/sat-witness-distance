import WitnessBounds
namespace SatReview.Gen.Hist.Iso
open Names
abbrev Assignment := Nat → Bool
def advance (u x p : Bool) := if u && x then !p else p

-- The first coefficient in the tape acts on the last variable.
def dot : Nat → Bits → Assignment → Bool
  | 0,_,_ => false
  | k+1,b,a => advance (b.getD 0 false) (a k) (dot k (b.drop 1) a)

def row (n : Nat) (a : Assignment) (b : Bits) :=
  dot n (b.drop 1) a == b.getD 0 false

def agree (n : Nat) (a c : Assignment) := ∀ i, i < n → a i = c i

theorem dotLocal {n : Nat} {a c : Assignment} (h : agree n a c) (b : Bits) :
    dot n b a = dot n b c := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [dot,dot,h n (Nat.lt_succ_self _),ih (fun i l => h i (Nat.lt_trans l (Nat.lt_succ_self _)))]

theorem rowLocal {n : Nat} {a c : Assignment} (h : agree n a c) (b : Bits) :
    row n a b = row n c b := by rw [row,row,dotLocal h]

theorem oneRow (n : Nat) (a : Assignment) :
    2*coinTotal (n+1) (fun b => bit (row n a b)) = tapes (n+1) := by
  have e (b : Bits) : bit (row n a (false::b)) + bit (row n a (true::b)) = 1 := by
    have u (x : Bool) : bit (x == false) + bit (x == true) = 1 := by cases x <;> rfl
    exact u (dot n b a)
  rw [coinTotal,← coinAdd,coinEq _ _ (fun _ => 1) (fun b _ => e b),coinConst,Nat.one_mul,tapes,twiceN]

def collision (n : Nat) (a c : Assignment) (b : Bits) :=
  bit (dot n b a == dot n b c)

theorem splitCollision (n : Nat) (a c : Assignment) (b : Bits) :
    collision (n+1) a c (false::b) + collision (n+1) a c (true::b) =
      if a n = c n then 2*collision n a c b else 1 := by
  have e (x y p q : Bool) :
      bit (advance false x p == advance false y q) + bit (advance true x p == advance true y q) =
      if x = y then 2*bit (p == q) else 1 := by
    cases x <;> cases y <;> cases p <;> cases q <;> rfl
  exact e (a n) (c n) (dot n b a) (dot n b c)
#print axioms dotLocal
#print axioms rowLocal
#print axioms oneRow
#print axioms splitCollision
end SatReview.Gen.Hist.Iso
