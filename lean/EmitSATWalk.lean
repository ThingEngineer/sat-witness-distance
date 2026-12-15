import BatchPrintProgram
namespace SatReview.Gen.Hist.VM.EmitSAT
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
def head (z x y : Bits) : Head := ⟨z,x,y,[]⟩
def skip : Listing := [.take 1 3 1 2,.put 2 false 3,.put 2 true 3]

theorem skipRun (z x y s : Bits) (r : Bank) :
    Runs EmitSAT.skip (mem (EmitSAT.head z x y) 0 0 s r) 2
      (mem (EmitSAT.head z (x.drop 1) (rev (x.take 1) y)) 0 0 s r) := by
  let t : Bank := []::[]::[]::[]::s::r
  have u := Route.one (Step.take [z] x (y::t) (show At EmitSAT.skip 0 (.take 1 3 1 2) from rfl))
  cases x with
  | nil => exact u.weaken (show 1 ≤ 2 from by decide)
  | cons v x =>
    cases v with
    | false => exact u.join (Route.one (Step.put [z,x] y t
        (show At EmitSAT.skip 1 (.put 2 false 3) from rfl)))
    | true => exact u.join (Route.one (Step.put [z,x] y t
        (show At EmitSAT.skip 2 (.put 2 true 3) from rfl)))

theorem walk (z x y s : Bits) (r : Bank) (i : Nat) :
    ∃ u v : Bits, rev v u = rev y x ∧ u.get? 0 = x.get? i ∧ v.length ≤ y.length+i ∧
    Runs (Schedule.cycle EmitSAT.skip) (mem (EmitSAT.head z x y) 0 0 (Schedule.counter i s) r)
      (loopCost 2 i) (mem (EmitSAT.head z u v) 0 0 s r) := by
  induction i generalizing x y with
  | zero => exact ⟨x,y,rfl,rfl,Nat.le_refl _,cycleEnd _ _ [] [] _ _⟩
  | succ i ih =>
    let a := x.drop 1
    let b := rev (x.take 1) y
    have e : rev b a = rev y x := by cases x <;> rfl
    have l : b.length ≤ y.length+1 := by
      cases x with
      | nil => exact Nat.le_succ _
      | cons => exact Nat.le_refl _
    cases ih a b with
    | intro u h =>
      cases h with
      | intro v p =>
        refine ⟨u,v,p.left.trans e,p.right.left.trans (Tableau.popCell x i),?_,?_⟩
        · rw [Nat.add_succ,← Nat.succ_add]
          exact Nat.le_trans p.right.right.left (Nat.add_le_add_right l _)
        rw [loopTick]
        exact Schedule.cycleStep (h:=EmitSAT.head z x y) (h':=EmitSAT.head z a b)
          (a:=[]) (b:=[]) (c:=[]) (d:=[]) (s:=Schedule.counter i s) (r:=r) (u:=r)
          (skipRun _ _ _ _ _) p.right.right.right
#print axioms skipRun
#print axioms walk
end SatReview.Gen.Hist.VM.EmitSAT
