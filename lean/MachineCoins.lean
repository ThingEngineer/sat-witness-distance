import MachineLaw
namespace SatReview.Gen.Hist.VM
open Names
variable {c : Code} {s : State} {k t : Nat} {f : Event}

theorem haltExec {v : Bool} (h : Fetch c s.pc (.stop v)) (n : Nat) (l : 1 ≤ n) (b : Bits) :
    execute c n s b = (v,s.left) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n => unfold Fetch at h; rw [execute,h]

theorem haltLaw {v : Bool} (h : Fetch c s.pc (.stop v))
    (e : ∀ b : Bits, b.length = t → f b = v) : Law c s 1 t f := by
  have z (n : Nat) : ∃ b : Bits, b.length = n := by
    induction n with
    | zero => exact ⟨[],rfl⟩
    | succ n ih => cases ih with | intro b l => exact ⟨false::b,congrArg Nat.succ l⟩
  constructor
  · intro n l
    have u (b : Bits) : bit (outcome c s n b) = bit v := by rw [outcome,haltExec h n l]
    unfold countYes
    rw [coinEq _ _ _ (fun b _ => u b),coinEq t _ _ (fun b p => congrArg bit (e b p)),
      coinConst,coinConst,rotateProduct,rotateProduct (tapes n),Nat.mul_comm (tapes t)]
  · intro n l b
    cases z t with
    | intro a u =>
      refine ⟨a,u,?_⟩
      rw [outcome,haltExec h n l,e a u]
  · intro n l b w
    rw [haltExec h n l,haltExec h _ (Nat.le_trans l (Nat.le_add_right n w))]

def fork (s : State) (z o : Nat) (v : Bool) : State := ⟨if v then o else z,s.left,s.right⟩

theorem flipExec {z o : Nat} (h : Fetch c s.pc (.toss z o)) (n : Nat) (b : Bits) :
    execute c (n+1) s b = execute c n (fork s z o ((b.get? 0).getD false)) (b.drop 1) := by
  unfold Fetch at h
  rw [execute,h]
  rfl

theorem flipCount {z o : Nat} (h : Fetch c s.pc (.toss z o)) (n : Nat) :
    countYes (n+1) (outcome c s (n+1)) =
      countYes n (outcome c (fork s z o false) n) + countYes n (outcome c (fork s z o true) n) := by
  unfold countYes outcome
  rw [coinTotal]
  have p (v : Bool) := coinEq n (fun b => bit (execute c (n+1) s (v::b)).fst)
      (fun b => bit (execute c n (fork s z o v) b).fst)
      (fun b _ => congrArg (fun u : Bool × Bits => bit u.fst) (flipExec h n (v::b)))
  rw [p false,p true]
#print axioms haltExec
#print axioms haltLaw
#print axioms flipExec
#print axioms flipCount
end SatReview.Gen.Hist.VM
