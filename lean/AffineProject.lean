import AffineClip
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
theorem clipDiscard (w x y : Bits) (r : Bank) :
    Route clipCode ⟨8,w::x::y::[]::r⟩ (w.length+1) ⟨9,[]::x::y::[]::r⟩ := by
  have l : At clipCode 8 (.take 0 9 8 8) := rfl
  induction w with
  | nil => exact take0 l [] _
  | cons d w ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ w.length)]
    cases d <;> exact (take0 l _ _).join ih

theorem clipReverse (w x y : Bits) (r : Bank) :
    Route clipCode ⟨9,w::x::y::[]::r⟩ (2*y.length+1) ⟨12,rev y w::x::[]::[]::r⟩ := by
  have l : At clipCode 9 (.take 2 12 10 11) := rfl
  induction y generalizing w with
  | nil => exact take2 l w x [] _
  | cons d y ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*y.length),Nat.add_assoc]
    have u := take2 l w x (d::y) ([]::r)
    cases d with
    | false => exact (u.join (put0 (show At clipCode 10 (.put 0 false 9) from rfl) w _)).join (ih _)
    | true => exact (u.join (put0 (show At clipCode 11 (.put 0 true 9) from rfl) w _)).join (ih _)

def clipTime (s t : Nat) := 6*s+2+1+(t+1)+(2*s+1)

theorem clipRun (w x : Bits) (k : Nat) :
    Route clipCode (ready 0 k x w) (clipTime x.length w.length)
      (ready clipCode.length k x (w.take (leading x))) := by
  let y := rev (w.take (leading x)) []
  let r := ([] : Bits)::zeros k
  have a := clipScan w x [] [] r
  have b := pull3 (show At clipCode 6 (.take 3 8 7 7) from rfl) (w.drop (leading x)) x y [] r
  have c := clipDiscard (w.drop (leading x)) x y r
  have d := clipReverse [] x (rev (w.take (leading x)) []) r
  rw [undo,revLen,List.length_nil,Nat.add_zero] at d
  have l := leadingLe x
  exact (((a.join b).join c).join d).weaken
    (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 6 l) 2) 1)
      (Nat.add_le_add_right (dropAtMost w _) 1))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_trans (takeAtMost w _) l)) 1))
#print axioms clipDiscard
#print axioms clipReverse
#print axioms clipRun
end SatReview.Gen.Hist.VM.Aff
