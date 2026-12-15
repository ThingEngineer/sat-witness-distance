import MachineCoins
namespace SatReview.Gen.Hist.VM
open Names
variable {c : Code} {s : State} {z o k t : Nat} {f : Event}

theorem flipLaw (h : Fetch c s.pc (.toss z o))
    (a : ∀ v, Law c (fork s z o v) k t (fun b => f (v::b))) :
    Law c s (k+1) (t+1) f := by
  constructor
  · intro n l
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ l)
    | succ n =>
      have lt := Nat.le_of_succ_le_succ l
      have e : countYes (t+1) f = countYes t (fun b => f (false::b)) +
          countYes t (fun b => f (true::b)) := rfl
      rw [flipCount h,e,tapes,tapes,← twiceN,← twiceN,Rank.reassoc,Rank.reassoc 2,
        Nat.mul_add (tapes t),Nat.mul_add (tapes n),(a false).counts n lt,(a true).counts n lt]
  · intro n l b
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ l)
    | succ n =>
      let v := (b.get? 0).getD false
      cases (a v).image n (Nat.le_of_succ_le_succ l) (b.drop 1) with
      | intro u e =>
        refine ⟨v::u,congrArg Nat.succ e.left,?_⟩
        rw [outcome,flipExec h]
        exact e.right
  · intro n l b w
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ l)
    | succ n =>
      rw [Nat.succ_add,flipExec h,flipExec h]
      exact (a _).stable n (Nat.le_of_succ_le_succ l) _ _
#print axioms flipLaw
end SatReview.Gen.Hist.VM
