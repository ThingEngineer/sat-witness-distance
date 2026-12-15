import ColumnsWalsh
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem wordStep (k n : Nat) :
    Direct.word (k+1) n = digit n 0::Direct.word k (n/2) := by
  apply congrArg (List.cons (digit n 0))
  apply Direct.serialEq
  intro i _
  rw [asBit,asBit,Nat.add_comm i 1]
  exact tailDigits n 1 i
def update (a t v : Bool) := if t then if a then !v else v else v
def combine (v u : Bool) := if v then u else !u
theorem low (a : Nat) : (a%2 = 0 ∧ digit a 0 = false) ∨ (a%2 = 1 ∧ digit a 0 = true) := by
  have h : digit a 0 = (a%2 == 1) := rfl
  rw [h]
  cases e : a%2 with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ n =>
    have l := Nat.mod_lt a (by decide : 0 < 2)
    rw [e] at l
    cases n with
    | zero => exact Or.inr ⟨rfl,rfl⟩
    | succ n => exact False.elim (Nat.not_le_of_gt l (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
theorem recStep (v : Bool) (k a t : Nat) :
    combine (update (digit a 0) (digit t 0) v) (Walsh.character k (a/2) (t/2)) =
      combine v (Walsh.character (k+1) a t) := by
  rw [Walsh.character]
  cases low a with
  | inl h => rw [h.left,h.right]; cases low t with
    | inl l => rw [l.left,l.right]; rfl
    | inr l => rw [l.left,l.right]; rfl
  | inr h => rw [h.left,h.right]; cases low t with
    | inl l => rw [l.left,l.right]; rfl
    | inr l =>
      rw [l.left,l.right]
      cases v <;> cases Walsh.character k (a/2) (t/2) <;> rfl
#print axioms wordStep
#print axioms low
#print axioms recStep
end SatReview.Gen.Hist.VM.Character
