import Fanout
namespace SatReview.Gen

-- Two physical copies per logical slot, with at most two units of
-- signed score change per copy. Only the lookup's own rows are counted.
def flipBill (a : Env) (rs : Rows) : Nat → Nat
  | 0 => 0
  | n+1 => flipBill a rs n + 4*occ n rs*bit (active a (aux n))

theorem weightedCap (a : Env) (rs : Rows) (i j bound : Nat)
    (le : i ≤ j) (h : ∀ k, i ≤ k → k < j → occ k rs ≤ bound) :
    flipBill a rs j + 4*bound*live a i ≤ flipBill a rs i + 4*bound*live a j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j le ih =>
    have small := ih (fun k lk hk => h k lk (Nat.lt_trans hk (Nat.lt_succ_self j)))
    have t := Nat.mul_le_mul_right (bit (active a (aux j)))
      (Nat.mul_le_mul_left 4 (h j le (Nat.lt_succ_self _)))
    have g := Nat.add_le_add small t
    rw [flipBill,live,Nat.add_right_comm _ _ (4*bound*live a i),
        Nat.mul_add (4*bound),← Nat.add_assoc (flipBill a rs i)]
    exact g

theorem singleLookupBudget (p : Constants) (addr : Bus) (r i : Nat) (d : List Nat)
    (a : Env) (pos : 0 < i) (w : wired p addr r i)
    (ok : valid a (lookup p r addr d i).rows) :
    let rs := (lookup p r addr d i).rows
    let j := (selection r d i).next
    flipBill a rs j ≤ flipBill a rs i + 4*(16+8*r)*(r+1+2*(r*r)) := by
  let rs := (lookup p r addr d i).rows
  let j := (selection r d i).next
  have f := weightedCap a rs i j (16+8*r) (selectionLaw r i d pos).grows
    (fun k lo hi => manuscriptFanout p addr r i k d pos w lo hi)
  have m := sparseLookup a p addr r i d pos ok
  have q := Nat.le_trans f (Nat.add_le_add_left (Nat.mul_le_mul_left (4*(16+8*r)) m) _)
  rw [Nat.mul_add _ (live a i),Nat.add_comm (flipBill a rs j),Nat.add_left_comm (flipBill a rs i)] at q
  exact plusCancel q

#print axioms weightedCap
#print axioms singleLookupBudget
end SatReview.Gen

