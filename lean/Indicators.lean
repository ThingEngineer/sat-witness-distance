import GoodRanks
namespace SatReview.Gen.Hist
open Names
variable {i j : Nat} {a b : Env} {xs : Signals}

theorem majDet (h : Free allNames false i) {x y z : Aux}
    (hx : InScope allNames i x) (hy : InScope allNames i y)
    (hz : InScope allNames i z) (term : Bool := false) :
    Det allNames i (majority x y z term) := by
  have eq : (majority x y z term i).next = i+1 := by cases term <;> rfl
  apply oneNew (majRun h hx hy hz term) eq (fun v => maj (av v x) (av v y) (av v z))
  · intro u v e
    rw [sameAux _ _ _ x e hx.left,sameAux _ _ _ y e hy.left,sameAux _ _ _ z e hz.left]
  · intro v
    have r := majorityTruth v x y z term i
    rw [auxRead] at r
    exact r

def foldAnd (p : Build Aux 0) (ys : Signals) :=
  ys.foldl (fun (acc : Build Aux 0) y => seqB acc fun z => majority z y (inv root)) p

theorem indDet (pos : 0 < i) (h : InScope allNames i xs) :
    Det allNames i (indicator xs) := by
  have f (ys : Signals) (e : InScope allNames i ys) (p : Build Aux 0)
      (hp : Det allNames i p) : Det allNames i (foldAnd p ys) := by
    induction ys generalizing p with
    | nil => exact hp
    | cons y ys ih =>
      apply ih e.right (seqB p (fun z => majority z y (inv root)))
      apply bindDet hp
      intro j ij z hz
      have u := available (Nat.lt_of_lt_of_le pos ij) false
      exact majDet u hz (raiseScope (x:=y) e.left ij) (z:=inv root) u.anchor
  cases xs with
  | nil => exact pureDet (x:=root) ⟨pos,True.intro⟩
  | cons x xs => exact f xs h.right (done x) (pureDet h.left)

theorem activeAnd (a : Env) (x y : Aux) (i : Nat) :
    valid a (majority x y (inv root) false i).rows →
    (active a (majority x y (inv root) false i).value = true ↔
      active a x = true ∧ active a y = true) := by
  intro ok
  have eq := (majorityTruth a x y (inv root) false i).mp ok
  have t : (majority x y (inv root) false i).value = aux i := rfl
  unfold active
  rw [t,eq,invVal]
  cases av a root <;> cases av a x <;> cases av a y <;> decide

theorem indAll (a : Env) (xs : Signals) (i : Nat) (ok : valid a (indicator xs i).rows) :
    active a (indicator xs i).value = true ↔ Every (fun x => active a x = true) xs := by
  have f (ys : Signals) (p : Build Aux 0) (h : valid a (foldAnd p ys i).rows) :
      valid a (p i).rows ∧ (active a (foldAnd p ys i).value = true ↔
      active a (p i).value = true ∧ Every (fun x => active a x = true) ys) := by
    induction ys generalizing p with
    | nil => exact ⟨h,⟨fun e => ⟨e,True.intro⟩,fun e => e.left⟩⟩
    | cons y ys ih =>
      let q := fun z => majority z y (inv root)
      have g := ih (seqB p q) h
      have s := (validSeq a p q i).mp g.left
      have u := activeAnd a (p i).value y (p i).next s.right
      refine ⟨s.left,Iff.trans g.right ?_⟩
      exact ⟨fun e => ⟨(u.mp e.left).left,(u.mp e.left).right,e.right⟩,
        fun e => ⟨u.mpr ⟨e.left,e.right.left⟩,e.right.right⟩⟩
  cases xs with
  | nil =>
    have t : active a root = true := by unfold active; cases av a root <;> rfl
    exact ⟨fun _ => True.intro,fun _ => t⟩
  | cons x ys => exact (f ys (done x) ok).right

def address (a : Env) : Signals → Nat
  | [] => 0
  | x :: xs => bit (active a x) + 2*address a xs

theorem addrBits (a : Env) (xs : Signals) :
    address a xs < 2^xs.length ∧
    ∀ j, j < xs.length → active a (xs.getD j root) = digit (address a xs) j := by
  induction xs with
  | nil => exact ⟨Nat.zero_lt_succ 0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | cons x xs ih =>
    have q := lowParts (active a x) (address a xs)
    constructor
    · rw [List.length_cons,Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
      exact shiftBound _ _ ih.left _
    · intro j h
      cases j with
      | zero => exact q.right.symm
      | succ j =>
        unfold digit
        rw [address,shiftSplit,q.left]
        exact ih.right j (Nat.lt_of_succ_lt_succ h)

theorem sameAddress (pos : 0 < i) (h : InScope allNames i xs) (e : preserve a b i) :
    address b xs = address a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [address,address,ih h.right]
    unfold active
    rw [sameAux a b i x e h.left.left,sameAux a b i root e pos]

theorem enumEvery {α : Type} (f : Nat × α → Prop) (xs : List α) (k : Nat) (d : α) :
    Every f (List.enumFrom k xs) ↔ ∀ j, j < xs.length → f (k+j,xs.getD j d) := by
  induction xs generalizing k with
  | nil => exact ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h),fun _ => True.intro⟩
  | cons x xs ih =>
    constructor
    · intro h j hj
      cases j with
      | zero => exact h.left
      | succ j =>
        rw [Nat.add_succ,← Nat.succ_add]
        exact (ih (k+1)).mp h.right j (Nat.lt_of_succ_lt_succ hj)
    · intro h
      refine ⟨h 0 (Nat.zero_lt_succ _),(ih (k+1)).mpr ?_⟩
      intro j hj
      rw [Nat.succ_add,← Nat.add_succ]
      exact h (j+1) (Nat.succ_lt_succ hj)

theorem allMap {α β : Type} (f : α → β) (p : β → Prop) (xs : List α) :
    Every p (xs.map f) ↔ Every (fun x => p (f x)) xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons _ _ ih => exact ⟨fun e => ⟨e.left,ih.mp e.right⟩,fun e => ⟨e.left,ih.mpr e.right⟩⟩

theorem matchBit (a : Env) (x : Aux) (t : Bool) :
    active a (if t then x else inv x) = true ↔ active a x = t := by
  unfold active
  cases t
  · rw [if_neg (by decide),invVal]
    cases av a root <;> cases av a x <;> decide
  · exact Iff.rfl

theorem indicatorExact (a : Env) (xs : Signals) (i k : Nat) (lt : k < 2^xs.length)
    (ok : valid a (indicator (signsFor xs k) i).rows) :
    active a (indicator (signsFor xs k) i).value = true ↔ address a xs = k := by
  apply Iff.trans (indAll _ _ _ ok)
  unfold signsFor
  apply Iff.trans (allMap _ _ _)
  apply Iff.trans (enumEvery _ xs 0 root)
  have g := addrBits a xs
  constructor
  · intro h
    apply digitsInject _ _ xs.length
    · intro j hj
      have t := h j hj
      rw [Nat.zero_add] at t
      exact (g.right j hj).symm.trans ((matchBit _ _ _).mp t)
    · rw [shiftSmall _ _ g.left,shiftSmall _ _ lt]
  · intro e j hj
    rw [Nat.zero_add]
    apply (matchBit _ _ _).mpr
    rw [← e]
    exact g.right j hj
#print axioms majDet
#print axioms indDet
#print axioms activeAnd
#print axioms indAll
#print axioms addrBits
#print axioms sameAddress
#print axioms enumEvery
#print axioms allMap
#print axioms matchBit
#print axioms indicatorExact
end SatReview.Gen.Hist
