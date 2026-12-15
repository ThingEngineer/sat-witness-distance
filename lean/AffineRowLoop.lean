import AffineRowBlock
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def rowsBlock := loopBlock 8 rowBlock

theorem runRows (x a b : Bits) (k : Nat) (y : Bits) (j N : Nat) (r : Bank)
    (u : vars (leading x) j ≤ N) :
    Runs rowsBlock (cells x a b k y (vars (leading x) j) 0 j r)
      (loopCost (rowCost (leading x) N) j)
      (cells x (a.drop (hashBits (leading x) j)) b (j+k)
        (rowsOut (leading x) j a y) (leading x) 0 0 r) := by
  induction j generalizing k a y with
  | zero =>
    rw [Nat.zero_add k]
    exact loopZero rowBlock [x,a,b,tally k,y,tally (leading x),[],[]] r
  | succ j ih =>
    let n := leading x
    let m := vars n j
    have l : m+n ≤ N := Nat.le_of_succ_le u
    have t := rowRun x a b k y j r m N l
    have z := ih (a.drop (n+1)) (k+1) (rowOut m n a y) (Nat.le_trans (Nat.le_add_right _ n) l)
    rw [dropAfter] at z
    rw [loopTick,Nat.succ_add j k]
    exact loopNext [x,a,b,tally k,y,tally (m+n+1),[],[]] (tally j) r t
      (spare _ _ _ _ _ _ _ _ _) z

theorem hashSpent (a : Bits) (d : Nat) (l : a.length ≤ d) : a.drop d = [] := by
  induction d generalizing a with
  | zero =>
    cases a with
    | nil => rfl
    | cons => exact False.elim (Nat.not_succ_le_zero _ l)
  | succ d ih =>
    cases a with
    | nil => rfl
    | cons _ a => exact ih a (Nat.le_of_succ_le_succ l)
#print axioms runRows
#print axioms hashSpent
end SatReview.Gen.Hist.VM.Aff
