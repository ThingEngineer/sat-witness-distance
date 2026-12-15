import ActiveCount
namespace SatReview.Gen

-- New labels equal to R, counted once each, from the first selection
-- leaf up to the last digit-tree root. Ports lie outside this interval.
theorem sparseSelection (a : Env) (r i : Nat) (d : List Nat) (pos : 0 < i)
    (ok : valid a (selection r d i).rows) :
    live a (selection r d i).next ≤ live a i + (r+1+2*(r*r)) := by
  let l := allocateLeaves r i
  let s := st r i
  let x := ia r i
  let y := da r i d
  have good := (selectParts a r i d).mp ok
  have f : Fresh i (2^r) l := leafNames r i
  have lo : i ≤ l.next := by rw [f.next]; exact Nat.le_add_right _ _
  have pl := Nat.lt_of_lt_of_le pos lo
  have sLaw : Layer true l.next l.value s.next [s.value] s.rows :=
    treeLaw true r _ _ pl f.before f.len
  have ps := Nat.lt_of_lt_of_le pl sLaw.grows
  have es := earlier _ f.before sLaw.grows
  have xLaw : Columns l.value (fun j => j) (List.range r) s.next x :=
    allColumns r _ _ _ _ ps es f.len
  have px := Nat.lt_of_lt_of_le ps xLaw.grows
  have ex := earlier _ es xLaw.grows
  have m : mass a l.value = 1 :=
    (oneLeaf r _ _ a pl f.before f.len good.left).mp good.right.left
  have lcnt : live a l.next = live a i + mass a l.value := freshLive a _ _
  have scnt : live a s.next = live a l.next + mass a l.value * r :=
    treeLive a true r _ _ pl f.before f.len (by rw [m]; exact Nat.le_refl _) good.left
  cases (massOne a l.value).mp m with
  | intro t ht =>
    have xcnt : live a x.next ≤ live a s.next + r*(List.range r).length :=
      columnsLive r _ _ (fun j => j) _ ps es f.len a t ht good.right.right.left
    have ycnt : live a y.next ≤ live a x.next + r*(List.range r).length :=
      columnsLive r _ _ (fun j => d.getD j 0) _ px ex f.len a t ht good.right.right.right
    have total := Nat.le_trans ycnt (Nat.add_le_add_right xcnt _)
    rw [rangeSize,scnt,lcnt,m,Nat.one_mul,Nat.add_right_comm (live a i) 1 r,
        Nat.add_assoc (live a i+r+1),
        Nat.add_assoc (live a i) r 1,Nat.add_assoc (live a i)] at total
    have two : 2*(r*r) = r*r+r*r := by rw [Nat.mul_comm 2,Nat.mul_succ,Nat.mul_one]
    rw [two]
    exact total

theorem sparseLookup (a : Env) (p : Constants) (addr : Bus) (r i : Nat)
    (d : List Nat) (pos : 0 < i) (ok : valid a (lookup p r addr d i).rows) :
    live a (selection r d i).next ≤ live a i + (r+1+2*(r*r)) :=
  sparseSelection a r i d pos ((lookupParts p addr r i d a).mp ok).left

#print axioms sparseSelection
#print axioms sparseLookup
end SatReview.Gen

