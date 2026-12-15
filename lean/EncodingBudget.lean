import ClauseCount
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {A : Type}

theorem unarySize (i : Nat) (t : Bits) : (unary i t).length = i+1+t.length := by
  induction i with
  | zero => exact Nat.add_comm _ 1
  | succ i ih => rw [unary,List.length_cons,ih,Nat.succ_add,Nat.succ_add,Nat.succ_add]

theorem listMinimum (put : A → Bits → Bits) (f : ∀ a t, t.length ≤ (put a t).length)
    (xs : List A) (t : Bits) : xs.length+1+t.length ≤ (putList put xs t).length := by
  induction xs with
  | nil => rw [putList,List.length_cons,List.length_nil,Nat.add_comm _ t.length]; exact Nat.le_refl _
  | cons x xs ih =>
    rw [putList,List.length_cons,List.length_cons,Nat.succ_add]
    exact Nat.succ_le_succ (Nat.le_trans ih (f x _))

theorem inputMinimum (g : CNF n) : inputSize g ≤ (putCNF g []).length := by
  have l : ∀ (a : Lit n) (t : Bits), t.length ≤ (putLit a t).length := by
    intro a t
    rw [putLit,unarySize,List.length_cons]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ _)
  have c := listMinimum (putList putLit) (fun a t =>
    Nat.le_trans (Nat.le_add_left _ _) (listMinimum putLit l a t)) g []
  rw [putCNF,unarySize,inputSize,Nat.succ_add,Nat.add_succ]
  exact Nat.add_le_add_left c _

theorem listMaximum (put : A → Bits → Bits) (k : Nat) (xs : List A) (t : Bits)
    (f : ∀ a, a ∈ xs → ∀ u, (put a u).length ≤ k+u.length) :
    (putList put xs t).length ≤ (k+1)*xs.length+(1+t.length) := by
  induction xs with
  | nil => rw [putList,List.length_cons,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_comm _ t.length]; exact Nat.le_refl _
  | cons x xs ih =>
    have p := f x (List.Mem.head _) (putList put xs t)
    have e := ih (fun a h => f a (List.Mem.tail x h))
    rw [putList,List.length_cons,List.length_cons,Nat.mul_succ,Nat.add_comm _ (k+1),
      Nat.add_assoc,Nat.succ_add]
    exact Nat.succ_le_succ (Nat.le_trans p (Nat.add_le_add_left e _))

theorem clauseMaximum (c : Clause n) (h : c.length ≤ 3) (t : Bits) :
    (putList putLit c t).length ≤ (n+3)*3+1+t.length := by
  have lit : ∀ a, a ∈ c → ∀ u : Bits, (putLit a u).length ≤ n+2+u.length := by
    intro a _ u
    rw [putLit,unarySize,List.length_cons,Nat.add_succ,Nat.succ_add (n+1),Nat.succ_add (a.idx.val),Nat.succ_add n]
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add_right (Nat.le_of_lt a.idx.isLt) _))
  rw [Nat.add_assoc]
  exact Nat.le_trans (listMaximum putLit (n+2) c t lit)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

theorem cnfMaximum (g : CNF n) (h : Width g) :
    (putCNF g []).length ≤ n+1 + (((n+3)*3+2)*g.length+1) := by
  rw [putCNF,unarySize]
  exact Nat.add_le_add_left (listMaximum (putList putLit) ((n+3)*3+1) g []
    (fun c hc => clauseMaximum c (h c hc))) _
#print axioms unarySize
#print axioms listMinimum
#print axioms inputMinimum
#print axioms listMaximum
#print axioms clauseMaximum
#print axioms cnfMaximum
end SatReview.Gen.Hist
