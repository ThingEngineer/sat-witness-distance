import AffineConvert
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
-- Return the first register as a raw bit string. Clear all remaining frames.
def eject (p : Nat) : Code :=
  [.pop false (p+4) (p+4) (p+1), .pop false (p+4) (p+2) (p+3),
   .push true false p, .push true true p, .pop false (p+5) (p+4) (p+4),
   .pop true (p+8) (p+6) (p+7), .push false false (p+5), .push false true (p+5),
   .stop true]

variable {c : Code} {p : Nat}

theorem unpackFirst (h : Loaded c p (eject p)) (x y t : Bits) :
    Path c ⟨p,frame x t,y⟩ (3*x.length+1) ⟨p+4,t,rev x y⟩ := by
  have l := popHere (h 0 (.pop false (p+4) (p+4) (p+1)) rfl)
  induction x generalizing y with
  | nil => exact l (false::t) y
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*x.length),Nat.add_assoc]
    have a := l (frame (v::x) t) y
    have b := popHere (h 1 (.pop false (p+4) (p+2) (p+3)) rfl) (v::frame x t) y
    cases v with
    | false => exact ((a.join b).join (pushHere (h 2 (.push true false p) rfl) y _)).join (ih _)
    | true => exact ((a.join b).join (pushHere (h 3 (.push true true p) rfl) y _)).join (ih _)

theorem clearFrames (h : Loaded c p (eject p)) (t y : Bits) :
    Path c ⟨p+4,t,y⟩ (t.length+1) ⟨p+5,[],y⟩ := by
  have l := popHere (h 4 (.pop false (p+5) (p+4) (p+4)) rfl)
  induction t with
  | nil => exact l [] y
  | cons v t ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ t.length)]
    cases v with
    | false => exact (l (false::t) y).join ih
    | true => exact (l (true::t) y).join ih

theorem sendFirst (h : Loaded c p (eject p)) (x y : Bits) :
    Path c ⟨p+5,y,x⟩ (2*x.length+1) ⟨p+8,rev x y,[]⟩ := by
  have l := popHere (h 5 (.pop true (p+8) (p+6) (p+7)) rfl)
  induction x generalizing y with
  | nil => exact l [] y
  | cons v x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have a := l (v::x) y
    cases v with
    | false => exact (a.join (pushHere (h 6 (.push false false (p+5)) rfl) y x)).join (ih _)
    | true => exact (a.join (pushHere (h 7 (.push false true (p+5)) rfl) y x)).join (ih _)

def ejectTime (n u : Nat) := 3*n+1+(u+1)+(2*n+1)

theorem ejectPath (h : Loaded c p (eject p)) (x t : Bits) :
    Path c ⟨p,frame x t,[]⟩ (ejectTime x.length t.length) ⟨p+8,x,[]⟩ := by
  have w := sendFirst h (rev x []) []
  rw [revLen,List.length_nil,Nat.add_zero,undo] at w
  exact ((unpackFirst h x [] t).join (clearFrames h t (rev x []))).join w
#print axioms unpackFirst
#print axioms clearFrames
#print axioms sendFirst
#print axioms ejectPath
end SatReview.Gen.Hist.VM.Aff
