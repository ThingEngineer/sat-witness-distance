import Products
namespace SatReview.Gen.Hist
open Names
variable {i r k l : Nat} {α β : Type} {rank : Bus} {ps : Pairs}

theorem convertValue (a : Env) (w : Wire) (i : Nat) :
    valid a (convert w i).rows ↔ a i = !xor2 (av a root) (readW a w) := by
  have e := linkTruth a w (aux i) (i+1)
  rw [auxRead] at e
  have u := joinValid a (special i).rows ((link w (aux i) (i+1)).rows ++ [])
  have v := joinValid a (link w (aux i) (i+1)).rows []
  exact ⟨fun h => e.mp (v.mp (u.mp h).right).left,
    fun h => u.mpr ⟨extraLabel a i,v.mpr ⟨e.mpr h,True.intro⟩⟩⟩

theorem convertDet (h : Free allNames false i) {w : Wire} (a : InScope allNames i w) :
    Det allNames i (convert w) := by
  apply oneNew (convertRun h a) rfl (fun v => !xor2 (av v root) (readW v w))
  · intro u v e
    rw [sameAux u v i root e h.anchor.left,oldWire u v i e w a.left]
  · exact fun v => convertValue v w i

def conversions (rank : Bus) (k : Nat) :=
  steps (fun j (acc : Signals) =>
    seqB (convert (rank.getD (j+1) R)) fun x => done (x :: acc)) [] k

theorem conversionDet (pos : 0 < i) (a : InScope allNames i rank) (k : Nat) :
    Det allNames i (conversions rank k) := by
  have h := available pos false
  unfold conversions
  apply stepDet
  · exact True.intro
  intro n j ij acc ha
  apply bindDet (convertDet (h.up ij) (raiseScope (inside a (n+1) h.anchor) ij))
  intro t jt x hx
  exact pureDet ⟨hx,raiseScope ha jt⟩

theorem conversionLength (rank : Bus) (k i : Nat) :
    (conversions rank k i).value.reverse.length = k := by
  have e (xs ys : Signals) : (List.reverseAux xs ys).length = xs.length + ys.length := by
    induction xs generalizing ys with
    | nil => exact (Nat.zero_add _).symm
    | cons x xs ih =>
      rw [List.reverseAux,ih,List.length_cons,List.length_cons,Nat.succ_add,Nat.add_succ]
  have t : (conversions rank k i).value.length = k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ ih
  exact (e _ []).trans t

theorem composeDet [View α] [View β] {c : Build α k} {f : α → Build β l}
    (p : Det allNames i c) (q : Det allNames (c i).next (f (c i).value)) :
    Det allNames i (seqB c f) := by
  have u := q.run
  refine ⟨⟨Nat.le_trans p.run.grows u.grows,app (raiseScope p.run.rows u.grows) u.rows,u.out⟩,?_,?_⟩
  · intro a
    cases p.existsFor a with
    | intro b hb =>
      cases q.existsFor b with
      | intro v hv =>
        exact ⟨v,keepBoth hb.left (keepTo hv.left p.run.grows),
          (validSeq v c f i).mpr ⟨stableRows p.run.rows hv.left hb.right,hv.right⟩⟩
  · intro a b ha hb e
    have s := (validSeq a c f i).mp ha
    have t := (validSeq b c f i).mp hb
    exact q.unique a b s.right t.right (p.unique a b s.left t.left e)

structure AxisData (r : Nat) (ps : Pairs) : Prop where
  tables : completePairs ps
  space : needs ps ≤ r-1

theorem scoreDet (pos : 0 < i) (a : InScope allNames i rank) (shape : AxisData r ps) :
    Det allNames i (scoring rank r ps) := by
  have c := conversionDet pos a (r-1)
  have t := terminalsDet (available (Nat.lt_of_lt_of_le pos c.run.grows) false)
    (reversed c.run.out) ps shape.tables (by rw [conversionLength];exact shape.space)
  exact composeDet (f:=fun xs => terminals xs.reverse ps) c t
#print axioms convertValue
#print axioms convertDet
#print axioms conversionDet
#print axioms conversionLength
#print axioms composeDet
#print axioms scoreDet
end SatReview.Gen.Hist
