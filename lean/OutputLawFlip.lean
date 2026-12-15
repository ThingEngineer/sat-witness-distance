import OutputLawLaw
namespace SatReview.Gen.Hist.VM.OutputLaw
open Names Iso
variable {c : Code} {s : State} {z o k t : Nat} {f : Response}
theorem branches (h : Fetch c s.pc (.toss z o)) (n : Nat) (p : Event) :
    score (n+1) p (observe c s (n+1)) =
      score n p (observe c (fork s z o false) n) + score n p (observe c (fork s z o true) n) := by
  unfold score countYes observe
  rw [coinTotal]
  have e (v : Bool) := coinEq n (fun b => bit (p (execute c (n+1) s (v::b)).snd))
      (fun b => bit (p (execute c n (fork s z o v) b).snd))
      (fun b _ => congrArg (fun u : Bool × Bits => bit (p u.snd)) (flipExec h n (v::b)))
  rw [e false,e true]

theorem flip (h : Fetch c s.pc (.toss z o))
    (a : ∀ v, OutputLaw.Law c (fork s z o v) k t (fun b => f (v::b))) :
    OutputLaw.Law c s (k+1) (t+1) f := by
  constructor
  · intro n l p
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ l)
    | succ n =>
      have lt := Nat.le_of_succ_le_succ l
      have e : score (t+1) p f = score t p (fun b => f (false::b)) +
          score t p (fun b => f (true::b)) := rfl
      rw [branches h,e,tapes,tapes,← twiceN,← twiceN,Rank.reassoc,Rank.reassoc 2,
        Nat.mul_add (tapes t),Nat.mul_add (tapes n),(a false).counts n lt,(a true).counts n lt]
  intro n l
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ l)
  | succ n =>
    rw [observe,flipExec h]
    exact (a false).empty n (Nat.le_of_succ_le_succ l)
#print axioms branches
#print axioms flip
end SatReview.Gen.Hist.VM.OutputLaw
