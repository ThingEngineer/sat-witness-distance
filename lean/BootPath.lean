import MachineBoot
namespace SatReview.Gen.Hist.VM
open Names
variable {c : Code} {p : Nat}
theorem loadPath (h : Loaded c p (loadCode p)) (x y z : Bits) :
    Path c ⟨p,frame y z,x⟩ (3*x.length+1) ⟨p+4,frame (rev x y) z,[]⟩ := by
  let e := popHere (h 0 (.pop true (p+4) (p+1) (p+2)) rfl)
  induction x generalizing y with
  | nil => exact e [] (frame y z)
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*x.length) 3,Nat.add_assoc]
    let t := frame y z
    have a := e (v::x) t
    have b := pushHere (h 3 (.push false true p) rfl) (v::t) x
    cases v with
    | false =>
      exact ((a.join (pushHere (h 1 (.push false false (p+3)) rfl) t x)).join b).join (ih (false::y))
    | true =>
      exact ((a.join (pushHere (h 2 (.push false true (p+3)) rfl) t x)).join b).join (ih (true::y))

def setup (k n : Nat) := 2*n+1+(k+1)+(3*n+1)

theorem startPath {k : Nat} (h : Loaded c 0 (boot k)) (x : Bits) :
    Path c ⟨0,x,[]⟩ (setup k x.length) (base (3+(k+1)+4) (x::zeros k)) := by
  have u := parts (a:=reverseCode) (q:=3) h rfl
  have v := parts u.right (prepareSize _ _)
  have r := reversePath u.left x []
  have t := preparePath (p:=3) v.left [] (rev x [])
  have l := loadPath (p:=3+(k+1)) v.right (rev x []) [] (pack (zeros k))
  have a : zeros (k+1) ++ [] = zeros (k+1) := by
    generalize zeros (k+1) = zs
    induction zs with
    | nil => rfl
    | cons y _ ih => exact congrArg (List.cons y) ih
  rw [a] at t
  rw [revLen,List.length_nil,Nat.add_zero,undo] at l
  exact (r.join t).join l
#print axioms loadPath
#print axioms startPath
end SatReview.Gen.Hist.VM
