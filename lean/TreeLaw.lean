import LayerLaw
namespace SatReview.Gen

theorem levelLaw (s : Bool) (t : Nat) (xs : Signals) (i : Nat)
    (pos : 0 < i) (start : early xs i) (size : xs.length = t+t) :
    let p := level s xs i
    p.value.length = t ∧ Layer s i xs p.next p.value p.rows := by
  induction t generalizing xs i with
  | zero =>
    cases xs with
    | nil => exact ⟨rfl,wireLayer s start⟩
    | cons _ _ => cases size
  | succ t ih =>
    rw [Nat.succ_add,Nat.add_succ] at size
    cases xs with
    | nil => cases size
    | cons x xs =>
      cases xs with
      | nil => cases size
      | cons y xs =>
        have h : early xs i := fun z hz => start z (List.Mem.tail _ (List.Mem.tail _ hz))
        have p := pairLayer s x y pos (start _ (List.Mem.head _))
          (start _ (List.Mem.tail _ (List.Mem.head _)))
        have q := ih xs (i+1) (Nat.lt_trans pos (Nat.lt_succ_self _))
          (earlier xs h p.grows) (Nat.succ.inj (Nat.succ.inj size))
        cases s with
        | false => exact ⟨congrArg Nat.succ q.left,parallel x y _ pos h p q.right⟩
        | true => exact ⟨congrArg Nat.succ q.left,parallel x y _ pos h p q.right⟩

def levels (s : Bool) (xs : Signals) (r : Nat) := steps (k:=0) (fun _ => level s) xs r

theorem levelsLaw (s : Bool) (r t : Nat) (xs : Signals) (i : Nat)
    (pos : 0 < i) (start : early xs i) (size : xs.length = t*2^r) :
    let p := levels s xs r i
    p.value.length = t ∧ Layer s i xs p.next p.value p.rows := by
  induction r generalizing t with
  | zero =>
    have u : xs.length = t*1 := size
    rw [Nat.mul_one] at u
    exact ⟨u,wireLayer s start⟩
  | succ r ih =>
    have en : xs.length = (t+t)*2^r := by
      rw [size,Nat.pow_succ,Nat.mul_comm (2^r) 2,← Rank.reassoc,
          Nat.mul_succ t 1,Nat.mul_one]
    have p := ih (t+t) en
    have q := levelLaw s t _ _ (Nat.lt_of_lt_of_le pos p.right.grows) p.right.ends p.left
    exact ⟨q.left,serial pos start p.right q.right⟩

theorem singletonOut (xs : Signals) (h : xs.length = 1) :
    xs = [xs.getD 0 (inv root)] := by
  cases xs with
  | nil => cases h
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons _ _ => cases h

theorem treeLaw (s : Bool) (r : Nat) (xs : Signals) (i : Nat)
    (pos : 0 < i) (start : early xs i) (size : xs.length = 2^r) :
    let p := tree r s xs i
    Layer s i xs p.next [p.value] p.rows := by
  have t := levelsLaw s r 1 xs i pos start (by rw [Nat.one_mul]; exact size)
  let p := levels s xs r i
  have h : Layer s i xs p.next p.value (p.rows ++ []) :=
    serial pos start t.right (wireLayer s t.right.ends)
  have eq : p.value = [p.value.getD 0 (inv root)] := singletonOut _ t.left
  have fin : Layer s i xs p.next [p.value.getD 0 (inv root)] (p.rows ++ []) :=
    Eq.mp (congrArg (fun l => Layer s i xs p.next l (p.rows ++ [])) eq) h
  exact fin

theorem rootPin (a : Env) (u : Aux) (i : Nat) :
    valid a (seqB (emitA (inv u) root root)
      (fun _ => emitA u (inv root) (inv root)) i).rows ↔ active a u = true := by
  have p : valid a [⟨liftA (inv u),R,R⟩,⟨liftA u,liftA (inv root),liftA (inv root)⟩] ↔
      active a u = true := by
    rw [valid,valid,valid]
    have h (x y : Bool) :
        ((!x || y || y) = true ∧ (x || !y || !y) = true ∧ True) ↔ (x == y) = true := by
      cases x <;> cases y <;> decide
    have e := h (av a u) (av a root)
    rw [← invVal,← invVal] at e
    exact e
  exact p

theorem oneLeaf (r i : Nat) (xs : Signals) (a : Env) (pos : 0 < i)
    (before : early xs i) (size : xs.length = 2^r)
    (ok : valid a (tree r true xs i).rows) :
    active a (tree r true xs i).value = true ↔ mass a xs = 1 := by
  have e := (treeLaw true r xs i pos before size).balance a ok (Or.inl rfl)
  rw [← e,mass,mass,Nat.add_zero]
  cases active a (tree r true xs i).value <;> decide

#print axioms levelLaw
#print axioms levelsLaw
#print axioms singletonOut
#print axioms treeLaw
#print axioms rootPin
#print axioms oneLeaf
end SatReview.Gen

