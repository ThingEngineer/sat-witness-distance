import BatchSave
namespace SatReview.Gen.Hist.VM
open Names
def saveLimit (D : Nat) := D+1+saveTime D D D
theorem saveMono {t x y D : Nat} (a : t ≤ D) (b : x ≤ D) (c : y ≤ D) :
    saveTime t x y ≤ saveTime D D D :=
  Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.succ_le_succ (Nat.mul_le_mul_left 3 b)) 1)
    (Nat.succ_le_succ c)) (Nat.succ_le_succ a)

theorem componentSpace {t x y D : Nat} (l : t+(x+y) ≤ D) : t ≤ D ∧ x ≤ D ∧ y ≤ D := by
  have a := Nat.le_trans (Nat.le_add_left _ _) l
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) l,Nat.le_trans (Nat.le_add_right _ _) a,
    Nat.le_trans (Nat.le_add_left _ _) a⟩

variable {ops : Code} {s : Config} {z : Bool × Bits}

theorem finishCall (packet tape b u v w : Bits) (r : Bank)
    (h : Route (batchCode ops) (simulate ops 27 batchPorts ⟨0,packet,[]⟩ tape (b::u::v::w::r))
      (2*tape.length+1) s) (a : Returns batchPorts (b::u::v::w::r) z s) :
    Route (batchCode ops) s (saveLimit (spaceTime packet.length tape.length))
      ⟨0,[]::[]::[]::b::u::v::frame (rev z.snd []) w::r⟩ := by
  cases a with
  | fault t x y =>
    have l := componentSpace (usedSpace h)
    exact ((clear19 ops t x (y::b::u::v::w::r)).join (saveCall ops t [] y b u v w r)).weaken
      (Nat.add_le_add (Nat.succ_le_succ l.right.left)
        (saveMono l.left (Nat.zero_le _) l.right.right))
  | exit _ t x y =>
    have l := componentSpace (usedSpace h)
    exact (saveCall ops t x y b u v w r).weaken
      (Nat.le_trans (saveMono l.left l.right.left l.right.right) (Nat.le_add_left _ _))

def callTime (s n : Nat) := prepareTime s n + (2*n+1 + saveLimit (spaceTime s n))
def recordAnswer (ops : Code) (x : Bits) (n : Nat) (t w : Bits) :=
  frame (rev (execute ops n ⟨0,x,[]⟩ t).snd []) w

theorem callRun (ops : Code) (x b : Bits) (n k : Nat) (w : Bits) (r : Bank) (e : n ≤ b.length) :
    Route (batchCode ops) (batchState 0 x b n (k+1) w r) (callTime x.length n)
      (batchState 0 x (b.drop n) n k (recordAnswer ops x n (b.take n) w) r) := by
  have l := (splitTape n b e).left
  cases interpreterRun (batchPlace ops) ⟨0,x,[]⟩ (b.take n) (bankTail x (b.drop n) n k w r) with
  | intro i j =>
    have z := j.left.join
      (finishCall x _ (b.drop n) (tally n) (tally k) w (rev x []::[]::r) j.left j.right)
    rw [l] at z
    exact (startCall ops x b n k w r e).join z
#print axioms saveMono
#print axioms componentSpace
#print axioms finishCall
#print axioms callRun
end SatReview.Gen.Hist.VM
