import TableFlow
namespace SatReview.Gen.Hist
open Names
variable {i : Nat} {xs : Signals} {b : Block}

def fill (i : Nat) (a : Env) (row : List Bool) :=
  install a i (fun j => if row.getD j false then av a root else !av a root)

theorem fillCorrect (i m : Nat) (row : List Bool) (p : Batch Signals 0)
    (h : Fresh i m p) (pos : 0 < i) (a : Env) :
    preserve a (fill i a row) i ∧ writes (fill i a row) p.value row := by
  let f := fun j => if row.getD j false then av a root else !av a root
  let u := install a i f
  have e : preserve a u i := fun _ hj => if_pos hj
  refine ⟨e,?_⟩
  intro j hj
  rw [h.len] at hj

  unfold active fill
  rw [h.index j hj,auxRead,installed,sameAux a u i root e pos]
  cases row.getD j false <;> cases av a root <;> rfl

def fixedF (xs : Signals) (b : Block) : Flow := fun i a =>
  let t := outBus b i
  matrixF xs t.value b t.next (fill i a (chosen a b xs))

theorem fixedSim (pos : 0 < i) (hx : InScope allNames i xs) (size : rowOK b xs) :
    Sim i (fixedTable xs b) (fixedF xs b) := by
  refine ⟨fixedRun (available pos false) hx b,?_⟩
  intro a u e h
  let t := outBus b i
  have f : Fresh i (b.rows.getD 0 []).length t := freshBooleans i _
  have scope : Run allNames i (eachA (fun _ : Bool => special) (b.rows.getD 0 [])) :=
    repeatRun (fun _ _ ij => specialRun ((available pos false).up ij))
  have agree := fillCorrect i _ (chosen u b xs) t f pos u
  have w : writes a t.value (chosen u b xs) := by
    unfold chosen
    rw [sameAddress pos hx e]
    exact fixedValue pos hx size a h
  have eq := writeUnique i _ _ t f pos _ _ w agree.right (keepBoth e agree.left)
  have m := matrixSim (Nat.lt_of_lt_of_le pos scope.grows) (raiseScope hx scope.grows) scope.out b
  exact m.agree a _ eq ((matrixSplit a xs b i).mp h)

#print axioms fillCorrect
#print axioms fixedSim
end SatReview.Gen.Hist
