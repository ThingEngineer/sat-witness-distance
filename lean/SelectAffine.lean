import SelectProgram
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def onLevel (L n m j : Nat) :=
  vote L (vars n (j+1)) (Iso.clauses n m (j+1))

theorem levelExact {n : Nat} (g : CNF n) (L j : Nat) (a : Bits) :
    choose L (putCNF (encode g (j+1) a) []) = onLevel L n g.length j := by
  rw [chooseExact,encodeSize]
  rfl

theorem levelIndependent {n : Nat} (g : CNF n) (L j : Nat) (a b : Bits) :
    choose L (putCNF (encode g (j+1) a) []) =
      choose L (putCNF (encode g (j+1) b) []) :=
  (levelExact g L j a).trans (levelExact g L j b).symm

theorem composed {n : Nat} (g : CNF n) (L j : Nat) (a b z : Bits)
    (l : j ≤ n) (e : a.length ≤ hashBits n (j+1)) :
    run (machine L) (run queryMachine (request g j a) b).snd z =
      (true,[onLevel L n g.length j]) := by
  rw [queryExact g j a b l e,runTotal]
  dsimp only
  rw [levelExact]

theorem clauseFloor (n m j : Nat) : 2*vars n (j+1) ≤ Iso.clauses n m (j+1) := by
  have e : 2*(n+(n+1)) = 4*n+2 := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,← Nat.add_assoc,← Rank.addProduct]
  have t : 2*(n+1) ≤ 4*n+2 :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_left _ n)) (Nat.le_of_eq e)
  have u : 2*vars n (j+1) = 2*(n+1)*j+(4*n+2) := by
    rw [variables,Nat.mul_succ,← Nat.add_assoc,Nat.add_comm n, Nat.add_assoc,
      Nat.mul_add,← Rank.reassoc,e]
  rw [u,Iso.clauses,Nat.mul_succ]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right j t) _) (Nat.le_add_left _ _)
#print axioms levelExact
#print axioms levelIndependent
#print axioms composed
#print axioms clauseFloor
end SatReview.Gen.Hist.VM.Selector
