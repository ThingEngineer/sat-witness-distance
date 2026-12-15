import SATListing
namespace SatReview.Gen.Hist.VM
open Names
def Judges (s : Config) (n : Nat) (Q : Prop) :=
  ∃ b : Bool, Solves satCode s n 0 (fun _ => b) ∧ (b = true ↔ Q)

variable {s u : Config} {n d k : Nat} {Q R : Prop}

theorem Judges.iff (h : Judges s n Q) (e : Q ↔ R) : Judges s n R := by
  cases h with
  | intro b a => exact ⟨b,a.left,a.right.trans e⟩

theorem Judges.before (h : Judges u n Q) (r : Route satCode s d u) (l : d+n ≤ k) :
    Judges s k Q := by
  cases h with
  | intro b a => exact ⟨b,(Solves.lead r a.left).weaken l,a.right⟩

theorem reject {xs : Bank} (r : Route satCode s d ⟨9,xs⟩)
    (l : d+1 ≤ k) (bad : Q → False) : Judges s k Q :=
  ⟨false,(Solves.lead r (Solves.halt pc9 (fun _ _ => rfl))).weaken l,
   ⟨fun h => (by cases h),fun h => False.elim (bad h)⟩⟩

def allowance (x : Bits) (k : Nat) := 16*x.length+k

theorem localCost (x : Bits) (h : n ≤ k) : n ≤ allowance x k :=
  Nat.le_trans h (Nat.le_add_left _ _)

theorem spend (x : Bits) (b : Bool) (k : Nat) {a d : Nat} (l : a+d ≤ 16) :
    a + allowance x (d+k) ≤ allowance (b::x) k := by
  unfold allowance
  rw [List.length_cons,Nat.mul_succ,Nat.add_left_comm a,← Nat.add_assoc a,
    Nat.add_assoc (16*x.length) 16]
  exact Nat.add_le_add_left (Nat.add_le_add_right l _) _

theorem spendFront (x : Bits) (b : Bool) (k : Nat) {a : Nat} (l : a ≤ 16) :
    a + allowance x k ≤ allowance (b::x) k := by
  have h := spend x b k (a:=a) (d:=0) l
  rw [Nat.zero_add] at h
  exact h

theorem spendTail (x : Bits) (k : Nat) (a : Nat) :
    a + allowance x k ≤ allowance x (a+k) :=
  Nat.le_of_eq (Nat.add_left_comm _ _ _)

def flag : Bool → Bits
  | false => []
  | true => [true]

def readBit (w : Bits) (i : Nat) := (w.get? i).getD false

def litTest (w x : Bits) (R : Bool → Bits → Prop) :=
  ∃ (l : Lit w.length) (t : Bits), x = putLit l t ∧ R (readBit w l.idx.val == l.sign) t
#print axioms Judges.iff
#print axioms Judges.before
#print axioms reject
#print axioms localCost
#print axioms spend
#print axioms spendFront
#print axioms spendTail
end SatReview.Gen.Hist.VM
