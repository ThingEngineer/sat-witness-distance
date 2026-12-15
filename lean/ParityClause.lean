import Fibers
namespace SatReview.Gen.Hist.Iso
open Names
variable {m : Nat}
def fresh (m : Nat) : Fin (m+1) := ⟨m,Nat.lt_succ_self _⟩
def promote (x : Fin m) : Fin (m+1) := ⟨x.val,Nat.lt_trans x.isLt (Nat.lt_succ_self _)⟩

def pin (g : CNF m) (i : Fin m) (v : Bool) : CNF m := [⟨i,v⟩]::g

def start (g : CNF m) := pin (padSource (Nat.le_succ m) g) (fresh m) false

-- One clause for each setting of the two inputs, including the copy case.
def rule (x p : Fin m) (u v w : Bool) : Clause (m+1) :=
  [⟨promote x,!v⟩,⟨promote p,!w⟩,⟨fresh m,advance u v w⟩]

def gate (g : CNF m) (x p : Fin m) (u : Bool) : CNF (m+1) :=
  rule x p u false false :: rule x p u false true ::
  rule x p u true false :: rule x p u true true :: padSource (Nat.le_succ m) g

theorem pinLaw (g : CNF m) (i : Fin m) (v : Bool) (a : Assignment) :
    Accept (pin g i v) a ↔ Accept g a ∧ a i.val = v := by
  unfold Accept pin
  rw [eval,clauseEval,clauseEval]
  dsimp only
  cases a i.val <;> cases v <;> cases eval a g <;> decide

theorem startLaw (g : CNF m) (a : Assignment) :
    Accept (start g) a ↔ Accept g a ∧ a m = false := by
  apply Iff.trans (pinLaw _ _ _ a)
  unfold Accept
  rw [padAccept]
  exact Iff.rfl

def testRow (u x p z v w : Bool) :=
  (x == !v) || ((p == !w) || ((z == advance u v w) || false))

theorem truthTable (u x p z t : Bool) :
    (testRow u x p z false false && (testRow u x p z false true &&
      (testRow u x p z true false && (testRow u x p z true true && t)))) = true ↔
      t = true ∧ z = advance u x p := by
  cases u <;> cases x <;> cases p <;> cases z <;> cases t <;> decide

theorem gateLaw (g : CNF m) (x p : Fin m) (u : Bool) (a : Assignment) :
    Accept (gate g x p u) a ↔ Accept g a ∧ a m = advance u (a x.val) (a p.val) := by
  unfold Accept gate
  rw [eval,eval,eval,eval,padAccept]
  exact truthTable u (a x.val) (a p.val) (a m) (eval a g)
#print axioms pinLaw
#print axioms startLaw
#print axioms truthTable
#print axioms gateLaw
end SatReview.Gen.Hist.Iso
