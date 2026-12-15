import AffinePadding
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- A row begins with the requested parity, then one coefficient per source variable.
def ladder (m : Nat) : Nat → Bits → Bits → Bits
  | 0,_,y => y
  | k+1,a,y => ladder m k (a.drop 1) (gateOut k (m+k) (a.getD 0 false) y)

def rowOut (m n : Nat) (a y : Bits) :=
  pinOut m false (ladder m n (a.drop 1) (pinOut (m+n) (a.getD 0 false) y))

def rowsOut (n : Nat) : Nat → Bits → Bits → Bits
  | 0,_,y => y
  | j+1,a,y => rowsOut n j (a.drop (n+1)) (rowOut (vars n j) n a y)

variable {m n : Nat}

theorem ladderCut (k : Nat) (a y : Bits) : ladder m k (a.take k) y = ladder m k a y := by
  induction k generalizing a y with
  | zero => rfl
  | succ k ih =>
    cases a with
    | nil => rfl
    | cons b a => exact ih a _

theorem rowCut (a y : Bits) : rowOut m n (a.take (n+1)) y = rowOut m n a y := by
  cases a with
  | nil => rfl
  | cons b a =>
    exact congrArg (pinOut m false) (ladderCut n a (pinOut (m+n) b y))

theorem ladderReverse (g : CNF m) (k : Nat) (h : k ≤ m) (a y t : Bits) :
    rev (pinOut m false (ladder m k a y)) (body g t) = rev y (body (chain g k h a) t) := by
  induction k generalizing a y with
  | zero => exact startReverse g y t
  | succ k ih =>
    let i : Fin (m+k+1) := ⟨k,Nat.lt_of_lt_of_le (show k < m from h)
      (Nat.le_trans (Nat.le_add_right _ k) (Nat.le_succ _))⟩
    rw [ladder,ih (Nat.le_of_succ_le h)]
    exact gateReverse (m+k) (chain g k (Nat.le_of_succ_le h) (a.drop 1)) i (a.getD 0 false) y t

theorem rowReverse (g : CNF m) (h : n ≤ m) (a y t : Bits) :
    rev (rowOut m n a y) (body g t) = rev y (body (addRow g h a) t) := by
  rw [rowOut,ladderReverse g n h]
  exact pinReverse _ (fresh (m+n)) (a.getD 0 false) _ _

theorem rowsReverse (g : CNF n) (j : Nat) (a y t : Bits) :
    rev (rowsOut n j a y) (body g t) = rev y (body (encode g j a) t) := by
  induction j generalizing a y with
  | zero => rfl
  | succ j ih =>
    rw [rowsOut,ih,← rowCut a y,rowReverse _ (grows n j)]
    rfl
#print axioms ladderCut
#print axioms rowCut
#print axioms ladderReverse
#print axioms rowReverse
#print axioms rowsReverse
end SatReview.Gen.Hist.VM.Aff
