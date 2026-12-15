import SelfReduceFinish
namespace SatReview.Gen.Hist.VM.SelfReduce
open Names Iso
def space (n L : Nat) := L+n*(n+5)
def Fits (n L j : Nat) (s : Node) :=
  s.left = j ∧ j ≤ n ∧ (unary n s.rest).length+j*(n+5) ≤ space n L ∧
    s.answer.length+j = n

theorem startFits {n : Nat} (g : CNF n) : Fits n (putCNF g []).length n (start g) :=
  ⟨rfl,Nat.le_refl _,Nat.le_refl _,Nat.zero_add _⟩

theorem growth (n j : Nat) (h : j < n) (v : Bool) (x : Bits) :
    (unary n (SelfReduce.unit j v x)).length ≤ (unary n x).length+(n+5) := by
  rw [SelfReduce.unit,unarySize,List.length_cons,List.length_cons,unarySize,
    List.length_cons,List.length_cons,unarySize,Nat.add_assoc (n+1)]
  apply Nat.add_le_add_left
  rw [Nat.add_comm x.length (n+5),Nat.add_right_comm n 5 x.length]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h x.length) 4)
    (Nat.le_succ _)

variable {n L j : Nat} {s : Node}
theorem room (h : Fits n L (j+1) s) (v : Bool) :
    (unary n (SelfReduce.next s v).rest).length + j*(n+5) ≤ space n L := by
  have l : s.left-1 = j := by rw [h.left]; rfl
  have b := h.right.right.left
  rw [Nat.succ_mul,Nat.add_comm (j*(n+5)),← Nat.add_assoc] at b
  unfold SelfReduce.next
  dsimp only
  rw [l]
  exact Nat.le_trans (Nat.add_le_add_right (growth n j h.right.left v _) _) b

theorem nextFits (h : Fits n L (j+1) s) (v : Bool) :
    Fits n L j (SelfReduce.next s v) := by
  have l : s.left-1 = j := by rw [h.left]; rfl
  refine ⟨l,Nat.le_trans (Nat.le_succ _) h.right.left,room h v,?_⟩
  exact (Nat.succ_add s.answer.length j).trans h.right.right.right
theorem queryFits (h : Fits n L (j+1) s) :
    (query n s).length ≤ space n L := Nat.le_trans (Nat.le_add_right _ _) (room h true)
#print axioms startFits
#print axioms growth
#print axioms room
#print axioms nextFits
#print axioms queryFits
end SatReview.Gen.Hist.VM.SelfReduce
