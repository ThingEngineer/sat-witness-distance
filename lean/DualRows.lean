import ConcreteLoop
namespace SatReview.Gen.Hist
open Names
variable {α β : Type} {k l : Nat}
def flipAll (a : Env) : Env := fun i => !(a i)
def Dual (c : Build α k) :=
  ∀ i a, valid a (c i).rows → valid (flipAll a) (c i).rows

theorem doneDual (x : α) : Dual (done x) := fun _ _ _ => True.intro
theorem bindDual {c : Build α k} {f : α → Build β l}
    (p : Dual c) (q : ∀ x, Dual (f x)) : Dual (seqB c f) := by
  intro i a h
  have u := (validSeq a c f i).mp h
  exact (validSeq _ c f i).mpr ⟨p _ _ u.left,q _ _ _ u.right⟩

theorem eachDual {f : α → Build β 0} (p : ∀ x, Dual (f x)) (ls : List α) :
    Dual (eachA f ls) := by
  induction ls with
  | nil => exact doneDual _
  | cons x xs ih =>
    rw [eachA]
    exact bindDual (p x) (fun _ => bindDual ih (fun _ => doneDual _))

theorem auxDual (a : Env) (x : Aux) : av (flipAll a) x = !(av a x) := by
  unfold av readW flipAll
  cases a (liftA x).id <;> cases (liftA x).pos <;> rfl

theorem majDual (x y z : Aux) (term : Bool := false) : Dual (majority x y z term) := by
  intro i a h
  apply (majorityTruth _ _ _ _ _ _).mpr
  rw [auxDual,auxDual,auxDual,auxDual,(majorityTruth _ _ _ _ _ _).mp h]
  cases av a x <;> cases av a y <;> cases av a z <;> rfl

theorem indDual (xs : Signals) : Dual (indicator xs) := by
  have u (ys : Signals) (p : Build Aux 0) (h : Dual p) : Dual (foldAnd p ys) := by
    induction ys generalizing p with
    | nil => exact h
    | cons y _ ih => exact ih (seqB p (fun z => majority z y (inv root))) (bindDual h (fun _ => majDual _ _ _))
  cases xs with
  | nil => exact doneDual _
  | cons x xs => exact u xs _ (doneDual x)

theorem activeDual (a : Env) (x : Aux) : active (flipAll a) x = active a x := by
  unfold active
  rw [auxDual,auxDual]
  cases av a x <;> cases av a root <;> rfl

theorem writesDual (ys : Signals) (ind : Aux) (row : List Bool) : Dual (writeRow ys ind row) := by
  intro i a h
  apply (writesExact _ _ _ _ _).right.mpr
  intro on j lt
  rw [activeDual] at on
  rw [activeDual]
  exact (writesExact _ _ _ _ _).right.mp h on j lt

theorem tableDual (xs : Signals) (b : Block) : Dual (fixedTable xs b) := by
  unfold fixedTable
  apply bindDual (eachDual (fun _ i a _ => extraLabel (flipAll a) i) _)
  intro ys
  apply bindDual
  · unfold forA
    apply bindDual
    · apply eachDual
      intro iy
      exact bindDual (indDual _) (fun _ => writesDual _ _ _)
    · exact fun _ => doneDual _
  · exact fun _ => doneDual _

#print axioms doneDual
#print axioms bindDual
#print axioms eachDual
#print axioms auxDual
#print axioms majDual
#print axioms indDual
#print axioms activeDual
#print axioms writesDual
#print axioms tableDual
end SatReview.Gen.Hist
