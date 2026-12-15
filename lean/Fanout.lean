import FanPorts
namespace SatReview.Gen

theorem selectFee (k r i : Nat) (d : List Nat) (nz : 0 < k) :
    occ k (selection r d i).rows =
      (occ k (allocateLeaves r i).rows + occ k (st r i).rows + 2*hit k (st r i).value.id)
        + (occ k (ia r i).rows + occ k (da r i d).rows) := by
  let l := allocateLeaves r i
  let s := st r i
  let x := ia r i
  let y := da r i d
  let q := emitA (inv s.value) root root s.next
  let t := emitA s.value (inv root) (inv root) s.next
  have first : occ k q.rows = hit k s.value.id + hit k 0 + hit k 0 + 0 := rfl
  have last : occ k t.rows = hit k s.value.id + hit k 0 + hit k 0 + 0 := rfl
  have e : (selection r d i).rows =
      l.rows ++ (s.rows ++ (q.rows ++ (t.rows ++ (x.rows ++ (y.rows ++ []))))) := rfl
  rw [e,occJoin,occJoin,occJoin,occJoin,occJoin,occNil,first,last,
      noHit k 0 (fun u => Nat.lt_irrefl _ (u ▸ nz))]
  have double (a : Nat) : 2*a = a+a := by rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
  rw [double]
  repeat rw [Nat.add_zero]
  repeat rw [Nat.add_assoc]

theorem treePortCap (p : Constants) (addr : Bus) (r i k : Nat) (d : List Nat)
    (pos : 0 < i) (w : wired p addr r i) (low : i ≤ k)
    (high : k < (selection r d i).next) :
    occ k (lookup p r addr d i).rows ≤ 14 + 8*r := by
  let l := allocateLeaves r i
  let s := st r i
  let x := ia r i
  let y := da r i d
  let z := selection r d i
  have nz := Nat.lt_of_lt_of_le pos low
  have f : Fresh i (2^r) l := leafNames r i
  have lo : i ≤ l.next := by rw [f.next]; exact Nat.le_add_right _ _
  have pl := Nat.lt_of_lt_of_le pos lo
  have sl : Layer true l.next l.value s.next [s.value] s.rows :=
    treeLaw true r _ _ pl f.before f.len
  have ps := Nat.lt_of_lt_of_le pl sl.grows
  have es := earlier _ f.before sl.grows
  have xl : Columns l.value (fun j => j) (List.range r) s.next x :=
    allColumns r _ _ _ _ ps es f.len
  have px := Nat.lt_of_lt_of_le ps xl.grows
  have ex := earlier _ es xl.grows
  have fr : occ k l.rows + 6*uses k l.value + paid k i ≤ 0 + paid k l.next :=
    freshPay k i _ nz
  have sel : occ k s.rows + 6*hit k s.value.id + paid k l.next ≤
      6*uses k l.value + paid k s.next :=
    treePay k _ true r _ nz pl f.before f.len
  have path := paySerial _ _ _ _ _ _ _ _ fr sel
  rw [Nat.zero_add] at path
  have path' : occ k l.rows + occ k s.rows + 2*hit k s.value.id + paid k i ≤
      0 + paid k s.next := by
    rw [Nat.zero_add]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (by decide)) _) _) path
  have c := columnsPay k s.next r l.value (fun j => j) (List.range r) nz ps es f.len
  have e := columnsPay k x.next r l.value (fun j => d.getD j 0) (List.range r) nz px ex f.len
  have col : occ k x.rows + occ k y.rows + (4*uses k x.value + 4*uses k y.value) +
      paid k s.next ≤ (4*uses k l.value)*(List.range r).length +
        (4*uses k l.value)*(List.range r).length + paid k y.next :=
    inParallel _ _ _ _ _ _ _ _ _ c e
  have total := payJoin _ _ _ _ _ _ _ path' col
  have pi : paid k i = 0 := if_neg (fun h => Nat.not_le_of_gt h low)
  have py : paid k y.next = 14 := if_pos high
  rw [pi,py,Nat.add_zero,Nat.zero_add,rangeSize,
      ← Nat.add_assoc _ (occ k x.rows + occ k y.rows)] at total
  have leaf : uses k l.value ≤ 1 := (leafAtMost k i _).left
  have single : 4*uses k l.value*r ≤ 4*r :=
    Nat.mul_le_mul_right r (Nat.mul_le_mul_left 4 leaf)
  have cap : 4*uses k l.value*r + 4*uses k l.value*r + 14 ≤ 14+8*r := by
    rw [Nat.add_comm _ 14,Rank.addProduct 4 4 r]
    exact Nat.add_le_add_left (Nat.add_le_add single single) _
  let portBlock := ports p addr x.value y.value r y.next
  have tail : occ k portBlock.rows ≤ 4*uses k x.value + 4*uses k y.value := by
    have h : ∀ j, j < r → (addr.getD j p.zero).id ≠ k := by
      intro j hj eq
      have lt := Nat.lt_of_lt_of_le (w j hj) low
      rw [eq] at lt
      exact Nat.lt_irrefl _ lt
    have t := portSum p addr x.value y.value y.next r k nz high h
    exact Nat.le_trans (Nat.le_of_eq t)
      (Nat.add_le_add (Nat.mul_le_mul_left 4 (prefixBound k r x.value nz))
        (Nat.mul_le_mul_left 4 (prefixBound k r y.value nz)))
  have eq : (lookup p r addr d i).rows = z.rows ++ (portBlock.rows ++ []) := rfl
  have g : occ k z.rows = (occ k l.rows + occ k s.rows + 2*hit k s.value.id)
      + (occ k x.rows + occ k y.rows) := selectFee k r i d nz
  rw [eq,occJoin,occNil,g]
  exact Nat.le_trans (Nat.add_le_add_left tail _) (Nat.le_trans total cap)

theorem manuscriptFanout (p : Constants) (addr : Bus) (r i k : Nat) (d : List Nat)
    (pos : 0 < i) (w : wired p addr r i) (low : i ≤ k)
    (high : k < (selection r d i).next) :
    occ k (lookup p r addr d i).rows ≤ 16+8*r :=
  Nat.le_trans (treePortCap p addr r i k d pos w low high)
    (Nat.add_le_add_right (by decide) _)

#print axioms selectFee
#print axioms treePortCap
#print axioms manuscriptFanout
end SatReview.Gen

