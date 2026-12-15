import Residue
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {g : CNF d.n} {m : MapData} {n : Nat}

def update (d : Input) (m : MapData) (n : Nat) : Input :=
  {d with maps := m :: d.maps, limit := n}

def omitted (m : MapData) (t : Nat) :=
  ¬ ∃ i, i < m.kept.length ∧ m.kept.getD i 0 = t

def justified (d : Input) (z : Word (owners d).length) (m : MapData) (slack : Nat) :=
  ∀ t, t < 2^d.r → omitted m t →
    ∃ L, predicts d z t L ∧ (owners d).length + slack + errorCap d < L

def Explains (d : Input) (z : Word (owners d).length) (slack : Nat) :=
  ∃ v, Sat (formula d) v ∧ 2*ham z v ≤ (owners d).length + slack

theorem explainsHalf (d : Input) (z : Word (owners d).length) (h : Close Half (formula d) z) :
    Explains d z 0 := by
  cases h with
  | intro v e =>
    refine ⟨v,e.left,?_⟩
    rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
    exact e.right

theorem indexCases (ls : List Nat) (t : Nat) :
    (∃ i, i < ls.length ∧ ls.getD i 0 = t) ∨ ¬ (∃ i, i < ls.length ∧ ls.getD i 0 = t) := by
  induction ls with
  | nil =>
    apply Or.inr
    intro h
    cases h with
    | intro i hi => exact Nat.not_lt_zero _ hi.left
  | cons x ls ih =>
    cases decEq x t with
    | isTrue e => exact Or.inl ⟨0,Nat.zero_lt_succ _,e⟩
    | isFalse e =>
      cases ih with
      | inl h =>
        cases h with
        | intro i hi => exact Or.inl ⟨i+1,Nat.succ_lt_succ hi.left,hi.right⟩
      | inr no =>
        apply Or.inr
        intro h
        cases h with
        | intro i hi =>
          cases i with
          | zero => exact e hi.right
          | succ i => exact no ⟨i,Nat.lt_of_succ_lt_succ hi.left,hi.right⟩

theorem nextLegal (l : Legal d g) (s : Step d.r m n d.limit) : Legal (update d m n) g :=
  ⟨l.src,l.width,l.room,Chain.push s l.maps⟩

theorem retainedExplainer (o : LayoutOK d) (z v : Word (owners d).length)
    (h : Sat (formula d) v) {slack : Nat} (near : 2*ham z v ≤ (owners d).length + slack)
    (test : justified d z m slack) : keptOld d.r m (rankOf d v) := by
  cases indexCases m.kept (rankOf d v % 2^d.r) with
  | inl e => exact Or.inr e
  | inr no =>
    cases test _ (Nat.mod_lt _ (powPos _)) no with
    | intro _ e => exact False.elim (Nat.not_le_of_gt (residueSafe o v h e.left e.right) near)

theorem forwardSat (l : Legal d g) (o : LayoutOK d) (s : Step d.r m n d.limit)
    (z : Word (owners d).length) {slack : Nat} (test : justified d z m slack)
    (goodAnswer : Explains d z slack) : Has (formula (update d m n)) := by
  cases goodAnswer with
  | intro v hv =>
    have e := (decodedSound l v hv.left).left
    have keep := retainedExplainer o z v hv.left hv.right test
    cases stepOnto s e.left keep with
    | intro j hj =>
      have f : Accept g (asBit (rebuild d.r d.maps (phi d.r m j))) := by
        rw [hj.right];exact e.right
      exact (hasGood (nextLegal l s) o.axis).mpr ⟨j,hj.left,f⟩

theorem noCreation (l : Legal d g) (o : LayoutOK d) (s : Step d.r m n d.limit)
    (h : Has (formula (update d m n))) : Has (formula d) := by
  cases (hasGood (nextLegal l s) o.axis).mp h with
  | intro j hj =>
    exact (hasGood l o.axis).mpr ⟨phi d.r m j,stepBound s hj.left,hj.right⟩

theorem querySurvival (l : Legal d g) (o : LayoutOK d) (s : Step d.r m n d.limit)
    (z : Word (owners d).length) {slack : Nat} (test : justified d z m slack)
    (oracle : Has (formula d) → Explains d z slack) :
    Has (formula (update d m n)) ↔ Has (formula d) :=
  ⟨noCreation l o s,fun h => forwardSat l o s z test (oracle h)⟩

-- The oracle promise is conditional on this query. No witness is fixed
-- across a trace and no accuracy premise is imposed on unsatisfiable inputs.
inductive Trace : Input → Input → Prop where
  | stop (d : Input) : Trace d d
  | round {d : Input} {m : MapData} {n slack : Nat} {last : Input}
      (s : Step d.r m n d.limit) (z : Word (owners d).length)
      (test : justified d z m slack) (oracle : Has (formula d) → Explains d z slack)
      (rest : Trace (update d m n) last) : Trace d last

theorem traceSurvival {last : Input} (l : Legal d g) (o : LayoutOK d) (h : Trace d last) :
    Has (formula last) ↔ Has (formula d) := by
  induction h with
  | stop => exact Iff.rfl
  | round s z test oracle _ ih =>
    exact Iff.trans (ih (nextLegal l s) ⟨o.axis,o.pos,o.fits⟩)
      (querySurvival l o s z test oracle)

theorem sourceSurvival {last : Input} (l : Legal d g) (o : LayoutOK d)
    (start : d.maps = []) (h : Trace d last) : Has (formula last) ↔ Has g :=
  Iff.trans (traceSurvival l o h) (initialQuery l o.axis start)
#print axioms explainsHalf
#print axioms indexCases
#print axioms nextLegal
#print axioms retainedExplainer
#print axioms forwardSat
#print axioms noCreation
#print axioms querySurvival
#print axioms traceSurvival
#print axioms sourceSurvival
end SatReview.Gen.Hist
