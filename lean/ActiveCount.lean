import LookupTheorem
namespace SatReview.Gen

-- Count all labels equal to the anchor below the allocation frontier.
def live (a : Env) : Nat → Nat
  | 0 => 0
  | n+1 => live a n + bit (active a (aux n))

theorem freshLive (a : Env) (js : List Nat) (i : Nat) :
    let p := eachA (fun _ : Nat => special) js i
    live a p.next = live a i + mass a p.value := by
  induction js generalizing i with
  | nil => rfl
  | cons _ js ih =>
    have h := ih (i+1)
    dsimp at h
    rw [live,Nat.add_assoc] at h
    exact h

theorem levelLive (a : Env) (s : Bool) (t i : Nat) (xs : Signals)
    (size : xs.length = t+t) :
    let p := level s xs i
    live a p.next = live a i + mass a p.value := by
  induction t generalizing xs i with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => cases size
  | succ t ih =>
    rw [Nat.succ_add,Nat.add_succ] at size
    cases xs with
    | nil => cases size
    | cons x xs =>
      cases xs with
      | nil => cases size
      | cons y xs =>
        have h := ih (i+1) xs (Nat.succ.inj (Nat.succ.inj size))
        dsimp at h
        rw [live,Nat.add_assoc] at h
        cases s <;> exact h

theorem levelsLive (a : Env) (s : Bool) (r t i : Nat) (xs : Signals)
    (pos : 0 < i) (start : early xs i) (size : xs.length = t*2^r)
    (small : mass a xs ≤ 1) (ok : valid a (levels s xs r i).rows) :
    live a (levels s xs r i).next = live a i + mass a xs * r := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    have en : xs.length = (t+t)*2^r := by
      rw [size,Nat.pow_succ,Nat.mul_comm (2^r) 2,← Rank.reassoc,
          Nat.mul_succ t 1,Nat.mul_one]
    let p := levels s xs r i
    let q := level s p.value p.next
    have hp := levelsLaw s r (t+t) xs i pos start en
    have hq := levelsLaw s (r+1) t xs i pos start size
    have u := (validSeq a (levels s xs r) (level s) i).mp ok
    have eq : live a q.next = live a p.next + mass a q.value :=
      levelLive a s t _ _ hp.left
    have qm : mass a q.value = mass a xs := hq.right.balance a ok (Or.inr small)
    have prev : live a p.next = live a i + mass a xs * r := ih _ en u.left
    rw [qm,prev,Nat.add_assoc] at eq
    exact eq

theorem treeLive (a : Env) (s : Bool) (r i : Nat) (xs : Signals)
    (pos : 0 < i) (start : early xs i) (len : xs.length = 2^r)
    (small : mass a xs ≤ 1) (ok : valid a (tree r s xs i).rows) :
    live a (tree r s xs i).next = live a i + mass a xs * r := by
  have h := (joinValid a (levels s xs r i).rows []).mp ok
  exact levelsLive a s r 1 i xs pos start (by rw [Nat.one_mul]; exact len) small h.left

theorem columnsLive (r i : Nat) (xs : Signals) (data : Nat → Nat) (js : List Nat)
    (pos : 0 < i) (start : early xs i) (len : xs.length = 2^r)
    (a : Env) (t : Nat) (pick : hot a xs t)
    (ok : valid a (eachA (column r xs data) js i).rows) :
    live a (eachA (column r xs data) js i).next ≤ live a i + r*js.length := by
  induction js generalizing i with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    let f := column r xs data
    let c := f j i
    let col := masked xs (fun k => digit (data k) j) 0
    have bounds := maskBounds xs (fun k => digit (data k) j) 0 i start pos
    have q := columnLayer r xs data j i pos start len
    have h := (pairRows i (f j) (eachA f js) List.cons a).mp ok
    have sm := maskSmall a xs t (fun k => digit (data k) j) pick
    have e : live a c.next = live a i + mass a col * r :=
      treeLive a false r i col pos bounds.left (bounds.right.trans len) sm h.left
    have l : mass a col * r ≤ r := by
      have g := Nat.mul_le_mul_right r sm
      rw [Nat.one_mul] at g
      exact g
    have prev := ih c.next (Nat.lt_of_lt_of_le pos q.grows) (earlier xs start q.grows) h.right
    have one : live a c.next ≤ live a i + r := by rw [e]; exact Nat.add_le_add_left l _
    have v := Nat.le_trans prev (Nat.add_le_add_right one (r*js.length))
    rw [Nat.add_right_comm (live a i) r,Nat.add_assoc] at v
    exact v

#print axioms freshLive
#print axioms levelLive
#print axioms levelsLive
#print axioms treeLive
#print axioms columnsLive
end SatReview.Gen

