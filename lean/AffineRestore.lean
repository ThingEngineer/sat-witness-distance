import AffineBody
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def copyCost (s : Nat) := 3*s+1+(2*s+1)

theorem copyRun (x b : Bits) (k : Nat) (y : Bits) (p : Nat) (r : Bank) :
    Runs copySource (cells x [] b k y p 0 0 r) (copyCost x.length)
      (cells x [] b k (rev (tailBody x) y) p 0 0 r) := by
  let z := rev (tailBody x) y
  have u := restoreSource (rev x []) b (tally k) z [] (tally p) [] ([]::r)
  rw [revLen,List.length_nil,Nat.add_zero,undo] at u
  exact (stripCopy x b (tally k) y [] (tally p) [] ([]::r)).join u

def resetBlock : Listing :=
  [.take 3 1 1 1, .take 5 2 1 1, .take 4 5 3 4, .put 1 false 2, .put 1 true 2]

theorem clearArity (x b k y : Bits) (p : Nat) (r : Bank) :
    Route resetBlock ⟨1,x::[]::b::k::y::tally p::r⟩ (p+1) ⟨2,x::[]::b::k::y::[]::r⟩ := by
  have a : At resetBlock 1 (.take 5 2 1 1) := rfl
  induction p with
  | zero => exact pull5 a x [] b k y [] _
  | succ p ih =>
    rw [Nat.add_comm (Nat.succ p) 1]
    exact (pull5 a x [] b k y (tally (p+1)) r).join ih

theorem resetOutput (x b k y z : Bits) (r : Bank) :
    Route resetBlock ⟨2,x::z::b::k::y::r⟩ (2*y.length+1) ⟨5,x::rev y z::b::k::[]::r⟩ := by
  have a : At resetBlock 2 (.take 4 5 3 4) := rfl
  induction y generalizing z with
  | nil => exact pull4 a x z b k [] _
  | cons d y ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*y.length),Nat.add_assoc]
    have u := pull4 a x z b k (d::y) r
    cases d with
    | false => exact (u.join (put1 (show At resetBlock 3 (.put 1 false 2) from rfl) x z _)).join (ih _)
    | true => exact (u.join (put1 (show At resetBlock 4 (.put 1 true 2) from rfl) x z _)).join (ih _)

def resetCost (p t : Nat) := 1+(p+1)+(2*t+1)

theorem resetRun (x b : Bits) (j : Nat) (y : Bits) (p : Nat) (r : Bank) :
    Runs resetBlock (cells x [] b (j+1) y p 0 0 r) (resetCost p y.length)
      (sliced 0 x (rev y []) b j ([]::[]::[]::r)).data := by
  have t := pull3 (show At resetBlock 0 (.take 3 1 1 1) from rfl) x [] b (tally (j+1))
    (y::tally p::[]::[]::[]::r)
  exact (t.join (clearArity x b (tally j) y p _)).join (resetOutput x b (tally j) y [] _)
#print axioms copyRun
#print axioms clearArity
#print axioms resetOutput
#print axioms resetRun
end SatReview.Gen.Hist.VM.Aff
