import SpliceBody
namespace SatReview.Gen.Hist.VM.Splice
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem splicePrice : Forge.price spliceCode = ⟨62,2⟩ := rfl
def fee := applyBudget (Forge.price spliceCode) Budget.size
def machine := timedDevice spliceCode.code fee.clock
def sizeOfBank (xs ys : Bus) (w j : Nat) (r : Bank) :=
  (VM.pack (arena (entry xs ys w j r))).length

theorem room (xs ys : Bus) (w j : Nat) (r : Bank)
    (l : j ≤ w) (size : ys.length = j) (len : w-j ≤ xs.length) :
    Good (sizeOfBank xs ys w j r) spliceCode (entry xs ys w j r) (result xs ys w j r) := by
  have cell (x : Bits) (h : x ∈ entry xs ys w j r) : x.length ≤ sizeOfBank xs ys w j r :=
    Nat.le_trans (Bypass.component h) (packedTail [[],[],[],[]] _)
  have u : (Roster.ticks w).length ≤ sizeOfBank xs ys w j r := by
    apply cell
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  exact spliceOk xs ys w j r (cell _ (.head _)) (cell _ (.tail _ (.head _))) l
    (Nat.le_of_succ_le (Nat.le_trans (Nat.le_of_eq (markersLen w [false]).symm) u)) size len

theorem spliceExact (xs ys : Bus) (w j : Nat) (r : Bank) (coins : Bits)
    (l : j ≤ w) (size : ys.length = j) (len : w-j ≤ xs.length) :
    run machine (VM.pack (arena (entry xs ys w j r))) coins =
      (true,VM.pack (arena (result xs ys w j r))) :=
  timedDeviceRun (room xs ys w j r l size len).sound fee.clock
    (Nat.le_trans (spliceCode.paid.covers (sizeOfBank xs ys w j r))
      (fee.covers (sizeOfBank xs ys w j r))) coins
#print axioms splicePrice
#print axioms room
#print axioms spliceExact
end SatReview.Gen.Hist.VM.Splice
