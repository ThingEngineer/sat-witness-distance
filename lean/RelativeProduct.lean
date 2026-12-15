import SignSearch
namespace SatReview.Gen.Hist
open Names
variable {i u v : Nat} {a : Env} {xs ys : Signals}

theorem timesTruth (a : Env) (x y : Aux) (i : Nat)
    (h : valid a (timesRel x y i).rows) :
    active a (timesRel x y i).value = (active a x == active a y) := by
  let p := majority x y (inv root) false i
  let q := majority x (inv y) root false p.next
  let r := majority (inv x) y root false q.next
  let z := majority p.value q.value r.value false r.next
  have l := (joinValid a p.rows (q.rows ++ (r.rows ++ z.rows))).mp h
  have m := (joinValid a q.rows (r.rows ++ z.rows)).mp l.right
  have n := (joinValid a r.rows z.rows).mp m.right
  have pe : av a p.value = maj (av a x) (av a y) (av a (inv root)) :=
    (majorityTruth a x y _ false i).mp l.left
  have qe : av a q.value = maj (av a x) (av a (inv y)) (av a root) :=
    (majorityTruth a x _ _ false p.next).mp m.left
  have re : av a r.value = maj (av a (inv x)) (av a y) (av a root) :=
    (majorityTruth a _ _ _ false q.next).mp n.left
  have ze : av a (timesRel x y i).value = maj (av a p.value) (av a q.value) (av a r.value) :=
    (majorityTruth a p.value q.value r.value false r.next).mp n.right
  unfold active
  rw [ze,pe,qe,re,invVal,invVal,invVal]
  cases av a root <;> cases av a x <;> cases av a y <;> rfl

def productArm (x : Aux) (ys : Signals) := eachA (timesRel x) ys

theorem productRow (x : Aux) (ys : Signals) (i : Nat) :
    (productArm x ys i).value.length = ys.length ∧
    ∀ a, valid a (productArm x ys i).rows → ∀ v, v < ys.length →
      active a ((productArm x ys i).value.getD v root) =
        (active a x == active a (ys.getD v root)) := by
  induction ys generalizing i with
  | nil => exact ⟨rfl,fun _ _ v h => False.elim (Nat.not_lt_zero v h)⟩
  | cons y ys ih =>
    let p := timesRel x y i
    let q := productArm x ys p.next
    have w := ih p.next
    refine ⟨congrArg Nat.succ w.left,?_⟩
    intro a ok v hv
    have e := (joinValid a p.rows (q.rows ++ [])).mp ok
    cases v with
    | zero => exact timesTruth a x y i e.left
    | succ v => exact w.right a ((joinValid _ _ _).mp e.right).left v (Nat.lt_of_succ_lt_succ hv)

theorem productPatch (xs ys : Signals) (i : Nat) :
    let b := pairsOf timesRel xs ys i
    b.value.length = xs.length*ys.length ∧
    ∀ a, valid a b.rows → ∀ u v, u < xs.length → v < ys.length →
      active a (b.value.getD (u*ys.length+v) root) =
        (active a (xs.getD u root) == active a (ys.getD v root)) := by
  induction xs generalizing i with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨rfl,fun _ _ u _ h => False.elim (Nat.not_lt_zero u h)⟩
  | cons x xs ih =>
    let p := productArm x ys i
    let t := eachA (fun x => productArm x ys) xs p.next
    let b := pairsOf timesRel xs ys p.next
    have w := ih p.next
    have plen : p.value.length = ys.length := (productRow x ys i).left
    have blen : b.value.length = xs.length*ys.length := w.left
    have eq : (pairsOf timesRel (x::xs) ys i).value = p.value ++ b.value := rfl
    dsimp only
    rw [eq,lenSignals,plen,blen,List.length_cons,Nat.succ_mul,Nat.add_comm _ ys.length]
    refine ⟨rfl,?_⟩
    intro a ok u v hu hv
    have h := (joinValid a (p.rows ++ (t.rows ++ [])) []).mp ok
    have g := (joinValid a p.rows (t.rows ++ [])).mp h.left
    cases u with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add,atLeft _ _ _ (Nat.lt_of_lt_of_eq hv plen.symm)]
      exact (productRow x ys i).right a g.left v hv
    | succ u =>
      have e := atRight p.value b.value (u*ys.length+v)
      rw [plen] at e
      rw [Nat.succ_mul,Nat.add_comm _ ys.length,Nat.add_assoc,e]
      exact w.right a g.right _ v (Nat.lt_of_succ_lt_succ hu) hv

#print axioms timesTruth
#print axioms productRow
#print axioms productPatch
end SatReview.Gen.Hist
