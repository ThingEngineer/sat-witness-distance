import ParityClause
namespace SatReview.Gen.Hist.Iso
open Names
variable {m n : Nat} {g : CNF m} {P : Assignment → Prop}
def chain (g : CNF m) : (k : Nat) → k ≤ m → Bits → CNF (m+k+1)
  | 0,_,_ => start g
  | k+1,h,b =>
    let x : Fin (m+k+1) := ⟨k,Nat.lt_of_lt_of_le (show k < m from h)
      (Nat.le_trans (Nat.le_add_right m k) (Nat.le_succ _))⟩
    gate (chain g k (Nat.le_of_succ_le h) (b.drop 1)) x (fresh (m+k)) (b.getD 0 false)

theorem chainLaw (f : Fiber n g P) (k : Nat) (h : k ≤ m) (b : Bits) :
    Fiber n (chain g k h b) P ∧ ∀ a, Accept (chain g k h b) a → a (m+k) = dot k b a := by
  induction k generalizing b with
  | zero =>
    exact ⟨newFiber f (start g) (fun _ => false) (fun _ _ _ => rfl) (startLaw g),
      fun a u => ((startLaw _ _).mp u).right⟩
  | succ k ih =>
    let x : Fin (m+k+1) := ⟨k,Nat.lt_of_lt_of_le (show k < m from h)
      (Nat.le_trans (Nat.le_add_right m k) (Nat.le_succ _))⟩
    let r := chain g k (Nat.le_of_succ_le h) (b.drop 1)
    let u := b.getD 0 false
    have w := ih (Nat.le_of_succ_le h) (b.drop 1)
    have z := gateLaw r x (fresh (m+k)) u
    refine ⟨newFiber w.left _ (fun a => advance u (a k) (a (m+k))) ?_ z,?_⟩
    · intro a c e
      dsimp only
      rw [e k x.isLt,e _ (Nat.lt_succ_self _)]
    · intro a p
      have l := (z a).mp p
      have y : a (m+k+1) = advance u (a k) (a (m+k)) := l.right
      exact y.trans (congrArg (advance u (a k)) (w.right a l.left))

def addRow (g : CNF m) (h : n ≤ m) (b : Bits) :=
  pin (chain g n h (b.drop 1)) (fresh (m+n)) (b.getD 0 false)

theorem addLaw (f : Fiber n g P) (h : n ≤ m) (b : Bits) :
    Fiber n (addRow g h b) (fun a => P a ∧ row n a b = true) := by
  have z := chainLaw f n h (b.drop 1)
  apply cutFiber z.left _ (fun a => row n a b = true)
  · intro a c e t
    exact (rowLocal e b).symm.trans t
  · intro a
    apply Iff.trans (pinLaw _ _ _ a)
    have iffBit (x y : Bool) : x = y ↔ (x == y) = true := by cases x <;> cases y <;> decide
    constructor
    · intro t
      exact ⟨t.left,(iffBit _ _).mp ((z.right a t.left).symm.trans t.right)⟩
    · intro t
      exact ⟨t.left,(z.right a t.left).trans ((iffBit _ _).mpr t.right)⟩
#print axioms chainLaw
#print axioms addLaw
end SatReview.Gen.Hist.Iso
