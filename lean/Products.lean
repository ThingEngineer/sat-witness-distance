import FixedTable
namespace SatReview.Gen.Hist
open Names
variable {i : Nat} {x y : Aux} {xs ys : Signals} {α β : Type} {S : Zone}

theorem eachDet [View β] {F : α → Prop} {p : α → Build β 0} {xs : List α}
    (h : Every F xs) (f : ∀ x, F x → ∀ j, i ≤ j → Det S j (p x)) :
    Det S i (eachA p xs) := by
  induction xs generalizing i with
  | nil => exact pureDet True.intro
  | cons x xs ih =>
    rw [eachA]
    apply bindDet (f x h.left i (Nat.le_refl _))
    intro j ij a ha
    apply bindDet (ih (i:=j) h.right (fun y hy k jk => f y hy k (Nat.le_trans ij jk)))
    intro k jk b hb
    exact pureDet ⟨raiseScope ha jk,hb⟩


theorem timesDet (h : Free allNames false i) (a : InScope allNames i x) (b : InScope allNames i y) :
    Det allNames i (timesRel x y) := by
  unfold timesRel
  apply bindDet (majDet h a b (z:=inv root) h.anchor)
  intro j ij u hu
  apply bindDet (majDet (h.up ij) (raiseScope a ij) (y:=inv y) (raiseScope b ij)
    (z:=root) (h.up ij).anchor)
  intro k jk v hv
  have ik := Nat.le_trans ij jk
  apply bindDet (majDet (h.up ik) (x:=inv x) (raiseScope a ik) (raiseScope b ik)
    (z:=root) (h.up ik).anchor)
  intro l kl w hw
  exact majDet (h.up (Nat.le_trans ik kl)) (raiseScope hu (Nat.le_trans jk kl))
    (raiseScope hv kl) hw

theorem pairsDet (h : Free allNames false i) (a : InScope allNames i xs) (b : InScope allNames i ys)
    {f : Aux → Aux → Build Aux 0}
    (g : ∀ j, Free allNames false j → ∀ x y, InScope allNames j x → InScope allNames j y → Det allNames j (f x y)) :
    Det allNames i (pairsOf f xs ys) := by
  unfold pairsOf
  apply bindDet
  · apply eachDet (F:=sees (Under allNames i)) (xs:=xs) a
    intro x hx j ij
    apply eachDet (F:=sees (Under allNames i)) (xs:=ys) b
    intro y hy k jk
    have ik := Nat.le_trans ij jk
    exact g k (h.up ik) x y (raiseScope (x:=x) hx ik) (raiseScope (x:=y) hy ik)
  · intro j _ rows hr
    exact pureDet (everyJoin (xs:=rows) (f:=sees (Under allNames j)) hr)


def completeAxis (bs : Axis) := Every (fun b : Block => b.rows.length = 2^b.width) bs
def needs : Pairs → Nat
  | [] => 0
  | (u,v) :: ps => (bitsUsed u + bitsUsed v) + needs ps
def completePairs (ps : Pairs) :=
  Every (fun uv : Axis × Axis => completeAxis uv.fst ∧ completeAxis uv.snd) ps

theorem usedCons (b : Block) (bs : Axis) :
    bitsUsed (b :: bs) = b.width + bitsUsed bs := by
  let f := fun (n : Nat) (c : Block) => n+c.width
  have go (n m : Nat) : bs.foldl f (n+m) = n + bs.foldl f m := by
    induction bs generalizing m with
    | nil => rfl
    | cons c cs ih =>
      rw [List.foldl,List.foldl]
      exact (congrArg (fun k => cs.foldl f k) (Nat.add_assoc n m c.width)).trans (ih (m+c.width))
  have e : bitsUsed (b :: bs) = bs.foldl f (0+b.width) := rfl
  rw [e,Nat.zero_add]
  exact go b.width 0

theorem takeLen (xs : Signals) (k : Nat) (le : k ≤ xs.length) :
    (xs.take k).length = k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ le)
    | cons x xs => exact congrArg Nat.succ (ih xs (Nat.le_of_succ_le_succ le))

theorem dropEnough {k n : Nat} (xs : Signals) (le : k+n ≤ xs.length) :
    n ≤ (xs.drop k).length := by
  induction k generalizing xs with
  | zero =>
    rw [Nat.zero_add] at le
    exact le
  | succ k ih =>
    rw [Nat.succ_add] at le
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ le)
    | cons x xs => exact ih xs (Nat.le_of_succ_le_succ le)

theorem axisDet (h : Free allNames false i) (a : InScope allNames i xs) (bs : Axis)
    (shape : completeAxis bs) (space : bitsUsed bs ≤ xs.length) :
    Det allNames i (axisRun xs bs) := by
  induction bs generalizing xs i with
  | nil => exact pureDet (x:=[root]) ⟨h.anchor,True.intro⟩
  | cons b bs ih =>
    rw [usedCons] at space
    have sz : rowOK b (xs.take b.width) := by
      unfold rowOK
      rw [takeLen xs b.width (Nat.le_trans (Nat.le_add_right _ _) space)]
      exact shape.left
    rw [axisRun]
    apply bindDet (fixedDet h.anchor.left (taking a b.width) sz)
    intro j ij u hu
    cases bs.isEmpty
    · rw [if_neg (by decide)]
      apply bindDet (ih (h.up ij) (raiseScope (dropping a b.width) ij) shape.right (dropEnough xs space))
      intro k jk v hv
      exact pairsDet (h.up (Nat.le_trans ij jk)) (raiseScope hu jk) hv
        (fun _ e _ _ t r => timesDet e t r)
    · exact pureDet hu

theorem terminalsDet (h : Free allNames false i) (a : InScope allNames i xs) (ps : Pairs)
    (shape : completePairs ps) (space : needs ps ≤ xs.length) :
    Det allNames i (terminals xs ps) := by
  induction ps generalizing xs i with
  | nil => exact pureDet (x:=([] : Signals)) True.intro
  | cons ab ps ih =>
    cases ab with
    | mk u v =>
      rw [needs] at space
      have p : bitsUsed u + bitsUsed v ≤ xs.length :=
        Nat.le_trans (Nat.le_add_right _ _) space
      have pu := takeLen xs (bitsUsed u) (Nat.le_trans (Nat.le_add_right _ _) p)
      have pv := takeLen (xs.drop (bitsUsed u)) (bitsUsed v) (dropEnough xs p)
      rw [terminals]
      apply bindDet (axisDet h (taking a _) u shape.left.left (Nat.le_of_eq pu.symm))
      intro j ij x hx
      apply bindDet (axisDet (h.up ij) (raiseScope (taking (dropping a _) _) ij) v
        shape.left.right (Nat.le_of_eq pv.symm))
      intro k jk y hy
      have ik := Nat.le_trans ij jk
      apply bindDet (pairsDet (h.up ik) (raiseScope hx jk) hy
        (f:=fun x y => majority x y root true) (fun _ e _ _ t r => majDet e t r e.anchor true))
      intro l kl here hh
      have il := Nat.le_trans ik kl
      apply bindDet (ih (h.up il) (raiseScope (dropping a _) il) shape.right (dropEnough xs space))
      intro m lm there ht
      exact pureDet (app (raiseScope hh lm) ht)
#print axioms eachDet
#print axioms timesDet
#print axioms pairsDet
#print axioms usedCons
#print axioms takeLen
#print axioms dropEnough
#print axioms axisDet
#print axioms terminalsDet
end SatReview.Gen.Hist
