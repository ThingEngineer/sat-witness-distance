import Cross
namespace SatReview.Gen.Hist
open Names
variable {i u v : Nat} {xs ys : Signals} {a : Env}

theorem atLeft (xs ys : Signals) (u : Nat) (h : u < xs.length) :
    (xs ++ ys).getD u root = xs.getD u root := by
  induction xs generalizing u with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs ih =>
    cases u with
    | zero => rfl
    | succ u => exact ih u (Nat.lt_of_succ_lt_succ h)

theorem atRight (xs ys : Signals) (u : Nat) :
    (xs ++ ys).getD (xs.length+u) root = ys.getD u root := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_add]
    exact ih

def arm (x : Aux) (ys : Signals) := eachA (term x) ys

theorem armSize (x : Aux) (ys : Signals) (i : Nat) :
    (arm x ys i).next = i + ys.length ∧ (arm x ys i).value.length = ys.length := by
  induction ys generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    have h := ih (i+1)
    refine ⟨h.left.trans ?_,congrArg Nat.succ h.right⟩
    rw [List.length_cons,Nat.add_right_comm]; rfl

theorem armIndex (x : Aux) (h : v < ys.length) (ok : valid a (arm x ys i).rows) :
    (arm x ys i).value.getD v root = aux (i+v) ∧
    a (i+v) = maj (av a x) (av a (ys.getD v root)) (a 0) := by
  induction ys generalizing i v with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons y ys ih =>
    have t := (joinValid a (term x y i).rows ((arm x ys (i+1)).rows ++ [])).mp ok
    cases v with
    | zero =>
      have q := (majorityTruth a x y root true i).mp t.left
      rw [auxRead,root,auxRead] at q
      exact ⟨rfl,q⟩
    | succ v =>
      have g := ih (i:=i+1) (Nat.lt_of_succ_lt_succ h) ((joinValid _ _ _).mp t.right).left
      rw [Nat.add_right_comm i 1 v] at g
      exact g

theorem lenSignals (xs ys : Signals) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [List.cons_append,List.length_cons,ih,List.length_cons,Nat.succ_add]

def patch (xs ys : Signals) := pairsOf term xs ys

theorem patchSize (xs ys : Signals) (i : Nat) :
    (patch xs ys i).next = i+xs.length*ys.length ∧
    (patch xs ys i).value.length = xs.length*ys.length := by
  induction xs generalizing i with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    let p := arm x ys i
    have h := ih p.next
    have q := armSize x ys i
    have e : (patch (x::xs) ys i).value = p.value ++ (patch xs ys p.next).value := rfl
    rw [e,lenSignals,h.right,List.length_cons,Nat.succ_mul,Nat.add_comm _ ys.length]
    refine ⟨h.left.trans ?_,congrArg (fun n => n + xs.length*ys.length) q.right⟩
    rw [← Nat.add_assoc]
    exact congrArg (fun n => n + xs.length*ys.length) q.left

theorem patchIndex (hu : u < xs.length) (hv : v < ys.length)
    (ok : valid a (patch xs ys i).rows) :
    (patch xs ys i).value.getD (u*ys.length+v) root = aux (i+(u*ys.length+v)) ∧
    a (i+(u*ys.length+v)) =
      maj (av a (xs.getD u root)) (av a (ys.getD v root)) (a 0) := by
  induction xs generalizing i u with
  | nil => exact False.elim (Nat.not_lt_zero _ hu)
  | cons x xs ih =>
    let p := arm x ys i
    let t := eachA (fun x => arm x ys) xs p.next
    have h := (joinValid a (p.rows ++ (t.rows ++ [])) []).mp ok
    have g := (joinValid a p.rows (t.rows ++ [])).mp h.left
    have q : p.next = i+ys.length ∧ p.value.length = ys.length := armSize x ys i
    have e : (patch (x::xs) ys i).value = p.value ++ (patch xs ys p.next).value := rfl
    rw [e]
    cases u with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add,atLeft _ _ _ (Nat.lt_of_lt_of_eq hv q.right.symm)]
      exact armIndex x hv g.left
    | succ u =>
      have r := ih (i:=p.next) (Nat.lt_of_succ_lt_succ hu) g.right
      have w := atRight p.value (patch xs ys p.next).value (u*ys.length+v)
      rw [q.right] at w
      rw [Nat.succ_mul,Nat.add_comm _ ys.length,Nat.add_assoc,w,← Nat.add_assoc,← q.left]
      exact r

#print axioms atLeft
#print axioms atRight
#print axioms armSize
#print axioms armIndex
#print axioms lenSignals
#print axioms patchSize
#print axioms patchIndex
end SatReview.Gen.Hist
