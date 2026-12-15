import ClockCopy
namespace SatReview.Gen.Hist.VM
open Names
theorem copyBack (x y : Bits) (r : Bank) :
    Route multiplyBlock ⟨6,x::y::r⟩ (2*y.length+1) ⟨0,rev y x::[]::r⟩ := by
  induction y generalizing x with
  | nil => exact take1 (show At multiplyBlock 6 (.take 1 0 7 8) from rfl) x [] r
  | cons b y ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*y.length),Nat.add_assoc]
    have a := take1 (show At multiplyBlock 6 (.take 1 0 7 8) from rfl) x (b::y) r
    cases b with
    | false => exact (a.join (put0 (show At multiplyBlock 7 (.put 0 false 6) from rfl) x _)).join (ih _)
    | true => exact (a.join (put0 (show At multiplyBlock 8 (.put 0 true 6) from rfl) x _)).join (ih _)

def copyTime (n : Nat) := 1+(3*n+2)+(2*n+1)

theorem moveCount (x : Bits) (k d : Nat) (r : Bank) :
    Route multiplyBlock ⟨0,x::[]::tally d::tally k::r⟩ (copyTime x.length*d+1)
      ⟨9,x::[]::[]::tally (k+d*(x.length+1))::r⟩ := by
  induction d generalizing k with
  | zero =>
    rw [Nat.zero_mul]
    exact take2 (show At multiplyBlock 0 (.take 2 9 1 1) from rfl) x [] [] _
  | succ d ih =>
    rw [Nat.mul_succ,Nat.add_comm (copyTime x.length*d),Nat.add_assoc,
      Nat.succ_mul d,Nat.add_comm (d*(x.length+1)),← Nat.add_assoc k]
    have a := take2 (show At multiplyBlock 0 (.take 2 9 1 1) from rfl) x [] (tally (d+1)) (tally k::r)
    have b := copyClock x [] (tally d) k r
    have c := copyBack [] (rev x []) (tally d::tally (k+(x.length+1))::r)
    rw [revLen,List.length_nil,Nat.add_zero,undo] at c
    exact ((a.join b).join c).join (ih _)

theorem returnCount (x : Bits) (k d : Nat) (r : Bank) :
    Route multiplyBlock ⟨9,x::[]::tally k::tally d::r⟩ (2*d+1)
      ⟨11,x::[]::tally (d+k)::[]::r⟩ := by
  induction d generalizing k with
  | zero =>
    rw [Nat.zero_add k]
    exact pull3 (show At multiplyBlock 9 (.take 3 11 10 10) from rfl) x [] _ [] r
  | succ d ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*d),Nat.add_assoc,Nat.succ_add d k]
    have a := pull3 (show At multiplyBlock 9 (.take 3 11 10 10) from rfl) x [] (tally k) (tally (d+1)) r
    exact (a.join (put2 (show At multiplyBlock 10 (.put 2 false 9) from rfl) x [] (tally k) _)).join (ih (k+1))
#print axioms copyBack
#print axioms moveCount
#print axioms returnCount
end SatReview.Gen.Hist.VM
