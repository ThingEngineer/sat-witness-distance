import AffineRuntime
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- Standalone format: unary j, a framed hash, then the source with j
-- initial declaration marks removed. Restoring those marks enforces j ≤ n.
def readCode : Listing :=
  [.take 0 2 2 1, .put 3 false 0,
   .take 0 6 6 3, .take 0 6 4 5, .put 1 false 2, .put 1 true 2,
   .take 1 9 7 8, .put 2 false 6, .put 2 true 6,
   .take 3 12 10 10, .put 0 true 11, .put 1 false 9,
   .take 1 14 13 13, .put 3 false 12]

theorem readLevel (x : Bits) (k : Nat) (r : Bank) :
    Route readCode ⟨0,x::[]::[]::tally k::r⟩ (2*leading x+1)
      ⟨2,tailBody x::[]::[]::tally (leading x+k)::r⟩ := by
  have l : At readCode 0 (.take 0 2 2 1) := rfl
  induction x generalizing k with
  | nil => rw [show leading [] = 0 from rfl,Nat.zero_add k]; exact take0 l [] _
  | cons v x ih =>
    have a := take0 l (v::x) ([]::[]::tally k::r)
    cases v with
    | false => rw [show leading (false::x) = 0 from rfl,Nat.zero_add k]; exact a
    | true =>
      rw [leading,Nat.mul_succ,Nat.add_comm (2*leading x),Nat.add_assoc,
        Nat.add_assoc (leading x) 1 k,Nat.add_comm 1 k]
      exact (a.join (push3 (show At readCode 1 (.put 3 false 0) from rfl) x [] [] _ _)).join (ih (k+1))

theorem pairInduct {motive : Bits → Prop} (x : Bits) (nil : motive [])
    (singleton : ∀ a, motive [a]) (cons : ∀ a b t, motive t → motive (a::b::t)) : motive x := by
  have h : motive x ∧ ∀ b, motive (b::x) := by
    induction x with
    | nil => exact ⟨nil,singleton⟩
    | cons b x ih => exact ⟨ih.right b,fun a => cons a b x ih.left⟩
  exact h.left

theorem readFrame (x y : Bits) (r : Bank) :
    Route readCode ⟨2,x::y::r⟩ (3*x.length+2)
      ⟨6,(unframe x y).snd::(unframe x y).fst::r⟩ := by
  have l : At readCode 2 (.take 0 6 6 3) := rfl
  have e : At readCode 3 (.take 0 6 4 5) := rfl
  induction x using pairInduct generalizing y with
  | nil => exact (take0 l [] _).weaken (by decide)
  | singleton v =>
    cases v with
    | false => exact (take0 l [false] _).weaken (by decide)
    | true => exact ((take0 l [true] _).join (take0 e [] _)).weaken (by decide)
  | cons a b x ih =>
    cases a with
    | false => exact (take0 l (false::b::x) _).weaken (Nat.le_trans (show 1 ≤ 2 by decide) (Nat.le_add_left _ _))
    | true =>
      have u := (take0 l (true::b::x) (y::r)).join (take0 e (b::x) _)
      have t : 3+(3*x.length+2) ≤ 3*(b::x).length.succ+2 := by
        rw [List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm 3]
        exact Nat.le_add_right (3*x.length+5) 3
      cases b with
      | false =>
        exact ((u.join (put1 (show At readCode 4 (.put 1 false 2) from rfl) x y r)).join
          (ih _)).weaken t
      | true =>
        exact ((u.join (put1 (show At readCode 5 (.put 1 true 2) from rfl) x y r)).join
          (ih _)).weaken t
#print axioms readLevel
#print axioms pairInduct
#print axioms readFrame
end SatReview.Gen.Hist.VM.Aff
