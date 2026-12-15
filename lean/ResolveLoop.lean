import ResolveState
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {n d : Nat} {a : Request n}
theorem writeStep (h : Safe a d) (g : Bits) (r : Bank) {k : Nat} (l : k < a.f.length) :
    Forge.Walk d 8 stepCode 1 (state a g k r) (state a g (k+1) r) := by
  let cl := a.f.getD k []
  let s := putList (putList putLit) (a.f.drop (k+1)) []
  have t := suffix a.f k l
  have b := below h l
  rw [(partStep a k).left] at b
  have u := clauseOk h.room a.p (part a k).value (part a k).next cl (tape (logPart a k) g)
    s r h.zero h.pos (h.width cl t.right) (accumulator h (Nat.le_of_lt l)) b
  rw [state,state,t.left,panel,panel,logStep,tapeJoin,(partStep a k).left,(partStep a k).right]
  exact once (panel a g k) (putList putLit cl s) ([]::[]::r) u

theorem walk (h : Safe a d) (g : Bits) (r : Bank) (k : Nat) (l : k ≤ a.f.length) :
    Forge.Walk d 8 stepCode k (state a g 0 r) (state a g k r) := by
  induction k with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih => exact (ih (Nat.le_of_succ_le l)).append (writeStep h g r l)

theorem exhausted (f : CNF n) : f.drop f.length = [] := by
  induction f with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem loop (h : Safe a d) (g : Bits) (r : Bank) :
    Good d (each 8 stepCode) (state a g 0 r) (panel a g a.f.length ++ ([]::[]::[]::r)) := by
  have t := walk h g r a.f.length (Nat.le_refl _)
  have e : state a g a.f.length r = panel a g a.f.length ++ ([false]::[]::[]::r) := by
    rw [state,exhausted]
    rfl
  rw [e] at t
  exact Forge.Walk.exit (panel a g a.f.length) [] ([]::[]::r) t h.count
#print axioms writeStep
#print axioms walk
#print axioms exhausted
#print axioms loop
end SatReview.Gen.Hist.VM.Resolve
