import AffineNative
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- At pc 6 the scan unwinds one counter bit for each saved source bit.
def clipCode : Listing :=
  [.take 1 6 1 2, .put 1 false 6, .put 3 false 3, .take 0 0 4 5,
   .put 2 false 0, .put 2 true 0, .take 3 8 7 7, .put 1 true 6,
   .take 0 9 8 8, .take 2 12 10 11, .put 0 false 9, .put 0 true 9]

theorem unwind (w x y z : Bits) (r : Bank) :
    Route clipCode ⟨6,w::x::y::(false::z)::r⟩ 2 ⟨6,w::(true::x)::y::z::r⟩ :=
  (pull3 (show At clipCode 6 (.take 3 8 7 7) from rfl) w x y (false::z) r).join
    (put1 (show At clipCode 7 (.put 1 true 6) from rfl) w x _)

theorem clipScan (w x y z : Bits) (r : Bank) :
    Route clipCode ⟨0,w::x::y::z::r⟩ (6*leading x+2)
      ⟨6,w.drop (leading x)::x::rev (w.take (leading x)) y::z::r⟩ := by
  have l : At clipCode 0 (.take 1 6 1 2) := rfl
  induction x generalizing w y z with
  | nil => exact (take1 l w [] _).weaken (by decide)
  | cons v x ih =>
    have a := take1 l w (v::x) (y::z::r)
    cases v with
    | false => exact a.join (put1 (show At clipCode 1 (.put 1 false 6) from rfl) w x _)
    | true =>
      have b := a.join (push3 (show At clipCode 2 (.put 3 false 3) from rfl) w x y z r)
      have c := b.join (take0 (show At clipCode 3 (.take 0 0 4 5) from rfl) w (x::y::(false::z)::r))
      rw [leading,Nat.mul_succ,Nat.add_comm (6*leading x),Nat.add_assoc]
      cases w with
      | nil =>
        have u := ih [] y (false::z)
        have e (i : Nat) : ([] : Bits).drop i = [] ∧ ([] : Bits).take i = [] := by
          cases i <;> exact ⟨rfl,rfl⟩
        rw [(e _).left,(e _).right] at u
        rw [show 6 = 4+2 from rfl,Nat.add_assoc 4 2, Nat.add_left_comm 4 2, Nat.add_comm 2 (4+_)]
        exact ((c.weaken (show 3 ≤ 4 by decide)).join u).join (unwind _ _ _ _ _)
      | cons t w =>
        rw [show 6 = 4+2 from rfl,Nat.add_assoc 4 2,Nat.add_left_comm 4 2]
        have e (i : Nat) : 2+(4+i) = 4+i+2 := Nat.add_comm _ _
        rw [e]
        cases t with
        | false =>
          have u := c.join (put2 (show At clipCode 4 (.put 2 false 0) from rfl) w x y _)
          exact (u.join (ih w (false::y) (false::z))).join (unwind _ _ _ _ _)
        | true =>
          have u := c.join (put2 (show At clipCode 5 (.put 2 true 0) from rfl) w x y _)
          exact (u.join (ih w (true::y) (false::z))).join (unwind _ _ _ _ _)
#print axioms unwind
#print axioms clipScan
end SatReview.Gen.Hist.VM.Aff
