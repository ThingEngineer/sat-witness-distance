import SafeUpdate
namespace SatReview.Gen.Hist
open Names
variable {n : Nat}
def scan (g : CNF n) (r : Nat) (ms : List MapData) : Nat → Option Nat
  | 0 => none
  | j+1 => if eval (asBit (rebuild r ms j)) g then some j else scan g r ms j

theorem scanSound (g : CNF n) (r : Nat) (ms : List MapData) (k j : Nat)
    (h : scan g r ms k = some j) :
    j < k ∧ Sat g (restrict n (asBit (rebuild r ms j))) := by
  induction k with
  | zero => cases h
  | succ k ih =>
    rw [scan] at h
    cases decEq (eval (asBit (rebuild r ms k)) g) true with
    | isTrue e =>
      rw [if_pos e] at h
      cases h
      exact ⟨Nat.lt_succ_self _,(finiteSat g _).mpr e⟩
    | isFalse e =>
      rw [if_neg e] at h
      exact ⟨Nat.lt_trans (ih h).left (Nat.lt_succ_self _),(ih h).right⟩

theorem scanComplete (g : CNF n) (r : Nat) (ms : List MapData) (k : Nat)
    (h : ∃ j, j < k ∧ Accept g (asBit (rebuild r ms j))) :
    ∃ j, scan g r ms k = some j := by
  induction k with
  | zero =>
    cases h with
    | intro j hj => exact False.elim (Nat.not_lt_zero j hj.left)
  | succ k ih =>
    rw [scan]
    cases decEq (eval (asBit (rebuild r ms k)) g) true with
    | isTrue yes => exact ⟨k,if_pos yes⟩
    | isFalse no =>
      rw [if_neg no]
      cases h with
      | intro j hj =>
        cases Nat.lt_or_ge j k with
        | inl p => exact ih ⟨j,p,hj.right⟩
        | inr p =>
          have e := Nat.le_antisymm (Nat.le_of_lt_succ hj.left) p
          rw [e] at hj
          exact False.elim (no hj.right)

variable {d : Input} {g : CNF d.n} {last : Input}
theorem queryScan (l : Legal d g) (o : LayoutOK d) :
    (∃ j, scan g d.r d.maps d.limit = some j) ↔ Has (formula d) := by
  constructor
  · intro h
    cases h with
    | intro j hj =>
      have e := scanSound _ _ _ _ _ hj
      exact (hasGood l o.axis).mpr ⟨j,e.left,(finiteSat g _).mp e.right⟩
  · intro h
    exact scanComplete _ _ _ _ ((hasGood l o.axis).mp h)

theorem traceScan (l : Legal d g) (o : LayoutOK d) (h : Trace d last) :
    (∃ j, scan g last.r last.maps last.limit = some j) ↔ Has (formula d) := by
  induction h with
  | stop => exact queryScan l o
  | round s z test oracle _ ih =>
    exact Iff.trans (ih (nextLegal l s) ⟨o.axis,o.pos,o.fits⟩)
      (querySurvival l o s z test oracle)

theorem decideSource (l : Legal d g) (o : LayoutOK d) (start : d.maps = [])
    (h : Trace d last) :
    (∃ j, scan g last.r last.maps last.limit = some j) ↔ Has g :=
  Iff.trans (traceScan l o h) (initialQuery l o.axis start)

#print axioms scanSound
#print axioms scanComplete
#print axioms queryScan
#print axioms traceScan
#print axioms decideSource
end SatReview.Gen.Hist
