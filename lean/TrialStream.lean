import IsolationDriver
namespace SatReview.Gen.Hist.VM
open Names
open Iso
-- A tape transducer either returns the first proposed assignment or
-- reports a miss with exactly the unused suffix available for retry.
inductive Reply where
  | hit (w : Bits)
  | miss (rest : Bits)

abbrev TrialFn := Bits → Nat → Bits → Reply

def resume (a : Reply) (f : Bits → Reply) :=
  match a with
  | .hit w => Reply.hit w
  | .miss r => f r

def sweep (F : TrialFn) (x : Bits) : Nat → Bits → Reply
  | 0,b => .miss b
  | k+1,b => resume (F x k b) (sweep F x k)

def iterations (f : Bits → Reply) : Nat → Bits → Reply
  | 0,b => .miss b
  | k+1,b => resume (f b) (iterations f k)

def asReply {n : Nat} (z : Bits) : Option (Word n) → Reply
  | none => .miss z
  | some v => .hit (serialize n (extend n v))

def Streams {n : Nat} (a : Attempt n) (f : Bits → Reply) :=
  ∀ b : Bits, b.length = a.cost → ∀ z, f (b++z) = asReply z (a.run b)

def shrinkingTape (f : Bits → Reply) :=
  ∀ b z, f b = .miss z → z.length ≤ b.length

theorem blankStream (n : Nat) : Streams (blank n) Reply.miss := by
  intro b e z
  cases b with
  | nil => rfl
  | cons => cases e

theorem splitTape (i : Nat) (b : Bits) (h : i ≤ b.length) :
    (b.take i).length = i ∧ b.take i ++ b.drop i = b := by
  induction i generalizing b with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    cases b with
    | nil => exact False.elim (Nat.not_succ_le_zero _ h)
    | cons v t =>
      have u := ih t (Nat.le_of_succ_le_succ h)
      exact ⟨congrArg Nat.succ u.left,congrArg (List.cons v) u.right⟩

theorem streamRetry {n : Nat} {a c : Attempt n} {f g : Bits → Reply}
    (u : Streams a f) (v : Streams c g) :
    Streams (retry a c) (fun b => resume (f b) g) := by
  intro b h z
  have e : b.length = a.cost+c.cost := h
  have l := splitTape a.cost b (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm))
  have s := congrArg List.length l.right
  rw [lenCat,l.left,e] at s
  have d : (b.drop a.cost).length = c.cost := Rank.cancelEq s
  have r := u _ l.left (b.drop a.cost++z)
  rw [← catLaw,l.right] at r
  unfold retry
  dsimp only
  rw [r]
  cases a.run (b.take a.cost) with
  | none => exact v _ d _
  | some => rfl
#print axioms blankStream
#print axioms splitTape
#print axioms streamRetry
end SatReview.Gen.Hist.VM
