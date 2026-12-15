import DirectRank
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
-- At fuel i, try rank i-1 first. Failure returns all the unspent tape.
def hunt (y : Bits) (n : Nat) (b : Bits) : Nat → Reply
  | 0 => .miss b
  | i+1 => if test y (word n i) then .hit (word n i) else hunt y n b i

def tick (s : Nat) := probeTime s + stepTime s

theorem huntAt (y b w : Bits) {i : Nat} (e : val w = i) :
    hunt y w.length b (i+1) =
      if test y w then .hit w else hunt y w.length b i := by
  rw [← e,hunt,canonical]

def returns (x y b w : Bits) (j k i : Nat) :=
  Route code ⟨16,bank x y b (tally j) w (zeros k)⟩
    (tick y.length*(i+1)+finishTime x.length y.length b.length j)
    (trialReturn code (k+6) j x (hunt y w.length b (i+1)))

theorem iterate (x y b w : Bits) (j k i : Nat) (l : w.length ≤ y.length)
    (eq : val w = i)
    (ih : ∀ z : Bits, z.length = w.length → val z+1 = i → returns x y b z j k (val z)) :
    returns x y b w j k i := by
  unfold returns
  rw [huntAt _ _ _ eq,Nat.mul_succ,Nat.add_comm (_*_)]
  have h := probe x y b (tally j) w (zeros k) l
  cases e : test y w <;> rw [e] at h
  · rw [if_neg (by decide)]
    cases countdown x y b (tally j) w (zeros k) l with
    | inl a =>
      rw [← eq,a.left,Nat.mul_zero]
      exact (h.join a.right).join ((missRun x y b j k).weaken (Nat.le_add_left _ _))
    | inr a =>
      cases a with
      | intro z u =>
        have v := u.left.symm.trans eq
        rw [← v,← u.right.left,Nat.add_assoc]
        exact (h.join u.right.right).join (ih z u.right.left v)
  · rw [if_pos rfl]
    exact (h.weaken (Nat.le_trans (Nat.le_add_right _ (stepTime y.length))
      (Nat.le_add_right _ _))).join ((hitRun x y b w j k).weaken (hitBound _ _ _ _ l))

theorem loopRun (x y b : Bits) (j k i : Nat) (w : Bits) (l : w.length ≤ y.length)
    (eq : val w = i) : returns x y b w j k i := by
  induction i generalizing w with
  | zero => exact iterate x y b w j k 0 l eq (fun _ _ h => by cases h)
  | succ i h =>
    apply iterate x y b w j k (i+1) l eq
    intro z u v
    have a := Nat.succ.inj v
    rw [a]
    exact h z (Nat.le_trans (Nat.le_of_eq u) l) a
#print axioms huntAt
#print axioms iterate
#print axioms loopRun
end SatReview.Gen.Hist.VM.Direct
