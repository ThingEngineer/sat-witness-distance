import TableRows
namespace SatReview.Gen.Hist
open Names
theorem freshBooleans (i : Nat) (js : List Bool) :
    Fresh i js.length (eachA (fun _ : Bool => special) js i) := by
  induction js generalizing i with
  | nil => exact ⟨rfl,rfl,(by intro x hx; cases hx),(fun j hj => False.elim (Nat.not_lt_zero j hj)),
      fun _ => True.intro⟩
  | cons j js ih =>
    let p := eachA (fun _ : Bool => special) js (i+1)
    have q := ih (i+1)
    have en : p.next = i + (j :: js).length := by
      have h : p.next = (i+1)+js.length := q.next
      rw [h,Nat.succ_add,List.length_cons,Nat.add_succ]
    refine ⟨en,congrArg Nat.succ q.len,?_,?_,?_⟩
    · have h : early (aux i :: p.value) p.next := by
        intro x hx
        cases hx with
        | head =>
          rw [en,List.length_cons,Nat.add_succ]
          exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
        | tail _ ht => exact q.before _ ht
      exact h
    · intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        rw [Nat.add_succ,← Nat.succ_add]
        exact q.index k (Nat.lt_of_succ_lt_succ hk)
    · intro a
      exact (pairRows i special (eachA (fun _ : Bool => special) js) List.cons a).mpr
        ⟨extraLabel a i,q.trivial a⟩

theorem writeUnique (i m : Nat) (row : List Bool) (p : Batch Signals 0) (h : Fresh i m p)
    (pos : 0 < i) (a b : Env) (ha : writes a p.value row) (hb : writes b p.value row)
    (e : preserve a b i) : preserve a b p.next := by
  have inj (x y r : Bool) (eq : (x == r) = (y == r)) : x = y := by
    revert eq
    cases x <;> cases y <;> cases r <;> decide
  intro j hj
  cases Nat.lt_or_ge j i with
  | inl lt => exact e _ lt
  | inr ge =>
    cases Nat.le.dest ge with
    | intro k hk =>
      rw [h.next,← hk] at hj
      have small := Rank.cancelLt hj
      have le : k < p.value.length := by rw [h.len]; exact small
      have eq := (hb k le).trans (ha k le).symm
      unfold active at eq
      rw [h.index k small,auxRead,auxRead,sameAux a b i root e pos] at eq
      rw [← hk]
      exact inj _ _ _ eq

theorem writeExists (i m : Nat) (row : List Bool) (p : Batch Signals 0)
    (h : Fresh i m p) (pos : 0 < i) (a : Env) :
    ∃ b, preserve a b i ∧ writes b p.value row := by
  let f := fun j => if row.getD j false then av a root else !av a root
  let b := install a i f
  have e : preserve a b i := fun _ hj => if_pos hj
  refine ⟨b,e,?_⟩
  intro j hj
  rw [h.len] at hj
  have u : b (i+j) = if row.getD j false then av a root else !av a root := installed _ _ f _
  unfold active
  rw [h.index j hj,auxRead,u,sameAux a b i root e pos]
  cases row.getD j false <;> cases av a root <;> rfl

def outBus (b : Block) (i : Nat) := eachA (fun _ : Bool => special) (b.rows.getD 0 []) i

theorem matrixSplit (a : Env) (xs : Signals) (b : Block) (i : Nat) :
    let t := outBus b i
    valid a (fixedTable xs b i).rows ↔ valid a (matrix xs t.value b t.next).rows := by
  let t := outBus b i
  have u := joinValid a t.rows ((matrix xs t.value b t.next).rows ++ [])
  have v := joinValid a (matrix xs t.value b t.next).rows []
  have f := freshBooleans i (b.rows.getD 0 [])
  exact ⟨fun e => (v.mp (u.mp e).right).left,
    fun e => u.mpr ⟨f.trivial a,v.mpr ⟨e,True.intro⟩⟩⟩

theorem outputLaw {i : Nat} {xs : Signals} {b : Block} (pos : 0 < i)
    (hx : InScope allNames i xs) (size : rowOK b xs) :
    Guarded (outBus b i).next (matrix xs (outBus b i).value b)
      (fun a => writes a (outBus b i).value (chosen a b xs)) := by
  have f : Run allNames i (eachA (fun _ : Bool => special) (b.rows.getD 0 [])) :=
    repeatRun (fun _ _ ij => specialRun ((available pos false).up ij))
  exact matrixGuard b size (Nat.lt_of_lt_of_le pos f.grows) (raiseScope hx f.grows) f.out

theorem fixedDet {i : Nat} {xs : Signals} {b : Block} (pos : 0 < i)
    (hx : InScope allNames i xs) (size : rowOK b xs) :
    Det allNames i (fixedTable xs b) := by
  let t := outBus b i
  have f : Fresh i (b.rows.getD 0 []).length t := freshBooleans i _
  have g := outputLaw pos hx size
  have le : i ≤ t.next := Nat.le.intro f.next.symm
  refine ⟨fixedRun (available pos false) hx b,?_,?_⟩
  · intro a
    cases writeExists i _ (chosen a b xs) t f pos a with
    | intro u hu =>
      have c : chosen u b xs = chosen a b xs := by
        unfold chosen
        rw [sameAddress pos hx hu.left]
      have hu' : writes u t.value (chosen u b xs) := by rw [c]; exact hu.right
      cases g.extend u hu' with
      | intro v hv => exact ⟨v,keepBoth hu.left (keepTo hv.left le),
          (matrixSplit v xs b i).mpr hv.right⟩
  · intro a u ha hu e
    have v := (matrixSplit a xs b i).mp ha
    have w := (matrixSplit u xs b i).mp hu
    have c : chosen u b xs = chosen a b xs := by
      unfold chosen
      rw [sameAddress pos hx e]
    have d : writes u t.value (chosen a b xs) := by rw [← c];exact g.sound u w
    exact g.unique a u v w (writeUnique i _ _ t f pos a u (g.sound a v) d e)

theorem fixedValue {i : Nat} {xs : Signals} {b : Block} (pos : 0 < i)
    (hx : InScope allNames i xs) (size : rowOK b xs) (a : Env)
    (h : valid a (fixedTable xs b i).rows) :
    writes a (fixedTable xs b i).value (chosen a b xs) :=
  (outputLaw pos hx size).sound a ((matrixSplit a xs b i).mp h)
#print axioms freshBooleans
#print axioms writeUnique
#print axioms writeExists
#print axioms matrixSplit
#print axioms outputLaw
#print axioms fixedDet
#print axioms fixedValue
end SatReview.Gen.Hist
