import FanColumns
namespace SatReview.Gen

def prefixUses (k : Nat) (xs : Signals) : Nat → Nat
  | 0 => 0
  | r+1 => prefixUses k xs r + hit k (xs.getD r root).id

theorem sumConsHits (k r : Nat) (x : Aux) (xs : Signals) :
    prefixUses k (x :: xs) (r+1) = hit k x.id + prefixUses k xs r := by
  induction r with
  | zero => exact Nat.zero_add _
  | succ r ih =>
    rw [prefixUses,ih,prefixUses,Nat.add_assoc]
    rfl

theorem prefixBound (k r : Nat) (xs : Signals) (nz : 0 < k) :
    prefixUses k xs r ≤ uses k xs := by
  induction r generalizing xs with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    cases xs with
    | nil =>
      have z : hit k (([] : Signals).getD r root).id = 0 := by
        cases r <;> exact noHit k 0 (fun e => Nat.lt_irrefl _ (e ▸ nz))
      rw [prefixUses,z,Nat.add_zero]
      exact ih []
    | cons x xs =>
      rw [sumConsHits,uses]
      exact Nat.add_le_add_left (ih _) _

theorem linkFee (k i : Nat) (x : Wire) (z : Aux) (nz : 0 < k) (ne : x.id ≠ k) :
    occ k (link x z i).rows = 4*hit k z.id := by
  have e : occ k (link x z i).rows =
      let q := hit k 0 + hit k x.id + hit k z.id
      q+(q+(q+(q+0))) := by
    cases x with
    | mk j b s => rfl
  rw [e,noHit k 0 (fun u => Nat.lt_irrefl _ (u ▸ nz)),noHit k x.id ne]
  unfold hit
  cases decide (z.id=k) <;> rfl

theorem dataFee (k i : Nat) (z : Aux) (nz : 0 < k) (lt : k < i) :
    occ k (dataBit z i).rows = 4*hit k z.id := by
  have ne : i ≠ k := fun u => Nat.lt_irrefl _ (u ▸ lt)
  have t : occ k (label i).rows = occ k (special i).rows := rfl
  have e : occ k (dataBit z i).rows =
      occ k (label i).rows + occ k ((link (plain i) z (i+1)).rows ++ []) :=
    occJoin _ _ _
  rw [e,t,incidenceFee k i nz,noHit k i ne,Nat.mul_zero,Nat.zero_add,occNil,
      linkFee k _ (plain i) z nz ne]

theorem portFee (p : Constants) (addr : Bus) (u v : Signals) (xs : Bus) (i j k : Nat)
    (nz : 0 < k) (lt : k < i) (ne : (addr.getD j p.zero).id ≠ k) :
    occ k (port p addr u v j xs i).rows =
      4*hit k (u.getD j root).id + 4*hit k (v.getD j root).id := by
  let a := link (addr.getD j p.zero) (u.getD j root) i
  let b := dataBit (v.getD j root) i
  have h : occ k (port p addr u v j xs i).rows = occ k a.rows + occ k (b.rows ++ []) :=
    occJoin k a.rows (b.rows ++ [])
  rw [h,occNil]
  have s : occ k a.rows = 4*hit k (u.getD j root).id :=
    linkFee k i (addr.getD j p.zero) _ nz ne
  have t : occ k b.rows = 4*hit k (v.getD j root).id := dataFee k i _ nz lt
  rw [s,t]

theorem portSum (p : Constants) (addr : Bus) (u v : Signals) (i r k : Nat)
    (nz : 0 < k) (lt : k < i) (w : ∀ j, j < r → (addr.getD j p.zero).id ≠ k) :
    occ k (ports p addr u v r i).rows =
      4*prefixUses k u r + 4*prefixUses k v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let b := ports p addr u v r i
    have h : occ k (ports p addr u v (r+1) i).rows =
        occ k b.rows + occ k (port p addr u v r b.value b.next).rows := occJoin _ _ _
    have next : b.next = i+r := portsNext _ _ _ _ _ _
    have prev : occ k b.rows = 4*prefixUses k u r + 4*prefixUses k v r :=
      ih (fun j hj => w j (Nat.lt_trans hj (Nat.lt_succ_self _)))
    rw [h,next,prev,portFee p addr u v _ _ _ k nz
      (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _)) (w r (Nat.lt_succ_self _)),
      prefixUses,prefixUses,Nat.mul_add,Nat.mul_add 4 (prefixUses k v r),swapPair]

#print axioms sumConsHits
#print axioms prefixBound
#print axioms linkFee
#print axioms dataFee
#print axioms portFee
#print axioms portSum
end SatReview.Gen

