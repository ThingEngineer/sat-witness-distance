import QueryCompactNative
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Every nonempty clause is indexed by its largest position plus one.
-- The key ignores order. Exact signed equality is still checked in the leaf.
variable {n : Nat}
def top : Clause n → Nat
  | [] => 0
  | x::xs =>
    let j := top xs
    if x.idx.val+1 ≤ j then j else x.idx.val+1

theorem topBound (c : Clause n) (x : Lit n) (l : x ∈ c) : x.idx.val+1 ≤ top c := by
  induction c with
  | nil => cases l
  | cons a c ih =>
    rw [top]
    dsimp only
    cases Nat.lt_or_ge (top c) (a.idx.val+1) with
    | inl e =>
      rw [if_neg (Nat.not_le_of_gt e)]
      cases l with
      | head => exact Nat.le_refl _
      | tail _ z => exact Nat.le_trans (ih z) (Nat.le_of_lt e)
    | inr e =>
      rw [if_pos e]
      cases l with
      | head => exact e
      | tail _ z => exact ih z

theorem topLeast (c : Clause n) (j : Nat) (l : ∀ x, x ∈ c → x.idx.val+1 ≤ j) :
    top c ≤ j := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons a c ih =>
    rw [top]
    dsimp only
    cases Nat.lt_or_ge (top c) (a.idx.val+1) with
    | inl e => rw [if_neg (Nat.not_le_of_gt e)]; exact l a (List.Mem.head _)
    | inr e => rw [if_pos e]; exact ih (fun x p => l x (List.Mem.tail _ p))

theorem topSame {c d : Clause n} (h : SameSigned c d) : top c = top d :=
  Nat.le_antisymm (topLeast _ _ (fun x p => topBound _ x ((h x).mp p)))
    (topLeast _ _ (fun x p => topBound _ x ((h x).mpr p)))

def path (c : Clause n) := digits (top c) (top c)
theorem pathEq {c d : Clause n} (h : path c = path d) : top c = top d := by
  have z := congrArg Selector.val h
  unfold path at z
  rw [digitsVal (Nat.le_refl _),digitsVal (Nat.le_refl _)] at z
  exact z
#print axioms topBound
#print axioms topLeast
#print axioms topSame
#print axioms pathEq
end SatReview.Gen.Hist.VM.Query
