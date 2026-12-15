import StandardTheorems
open SatReview SatReview.Gen.Hist.VM
open SatReview.Gen.Hist.VM.TapeTM
namespace Challenge

-- A padded or truncated coin stream is indistinguishable in the clocked machine.
theorem normalize (p : Table) (n : Nat) (s : Snapshot) (b : Bits) :
    compute p n s (Resize.fit n b) = compute p n s b := by
  induction n generalizing s b with
  | zero => rfl
  | succ n ih =>
    rw [compute,compute]
    cases p.get? s.pc with
    | none => rfl
    | some c =>
      cases c with
      | halt => rfl
      | inspect => exact ih _ _
      | toss => exact ih _ _

theorem unboundedSound (L : Language) (m : Machine)
    (h : ∀ x (b : Bits), b.length = m.clock.bound x.length → acceptsTM m x b → L x)
    (x b : Bits) (a : acceptsTM m x b) : L x := by
  apply h x _ (Resize.length (m.clock.bound x.length) b)
  unfold acceptsTM result
  rw [normalize]
  exact a

theorem allLengths (m : Machine) (h : Standard.total m) (j : Nat) (x b : Bits) :
    (result m (unary j x) b).snd.length = j := by
  have e : (result m (unary j x) (Resize.fit (m.clock.bound (unary j x).length) b)).snd.length = j :=
    (h j x).right _ (Resize.length _ b)
  unfold result at e
  rw [normalize] at e
  exact e

theorem ro (cs : Cells) : (readout cs).length ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    cases c with
    | none => exact Nat.zero_le _
    | some => exact Nat.succ_le_succ ih

theorem move (t : Tape) (u : Edit) : (edit t u).here.length ≤ t.here.length+1 := by
  cases t with
  | mk past here =>
    cases u <;> cases here <;> first | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _) | exact Nat.zero_le _

theorem grow (s : Snapshot) (v : Bool) (c : Cmd) :
    (step s v c).a.here.length ≤ s.a.here.length+1 := by
  cases c with
  | inspect side e z o =>
    cases side with
    | false => exact move _ _
    | true => exact Nat.le_succ _
  | toss => exact Nat.le_succ _
  | halt => exact Nat.le_succ _

theorem cap (p : Table) (n : Nat) (s : Snapshot) (b : Bits) :
    (compute p n s b).snd.length ≤ s.a.here.length + n := by
  induction n generalizing s b with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have aux (c : Cmd) : (compute p n (step s (readBit b 0) c) (b.drop 1)).snd.length ≤
        s.a.here.length + (n+1) := by
      rw [Nat.add_comm n 1, ← Nat.add_assoc]
      exact Nat.le_trans (ih _ _) (Nat.add_le_add_right (grow _ _ _) _)
    rw [compute]
    cases p.get? s.pc with
    | none => exact Nat.zero_le _
    | some c =>
      cases c with
      | halt => exact Nat.le_trans (ro _) (Nat.le_add_right _ _)
      | inspect => exact aux _
      | toss => exact aux _

theorem outputBound (m : Machine) (x b : Bits) :
    (result m x b).snd.length ≤ x.length + m.clock.bound x.length := by
  have e : (result m x b).snd.length ≤ (x.map some).length + m.clock.bound x.length :=
    cap m.table (m.clock.bound x.length) (start x) b
  have eq (u : Bits) : (u.map some).length = u.length := by
    induction u with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  rw [eq] at e
  exact e

#print axioms normalize
#print axioms unboundedSound
#print axioms allLengths
#print axioms outputBound
#print axioms TMCall.pClasses
#print axioms TMCall.rpClasses
#print axioms Standard.manuscript
#print axioms Standard.sheldonYoung
end Challenge
