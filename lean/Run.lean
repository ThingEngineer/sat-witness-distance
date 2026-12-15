import Scope
namespace SatReview.Gen.Names
variable {α β : Type} {S : Zone} {i j k l : Nat} {t : Bool}

structure Free (S : Zone) (t : Bool) (i : Nat) : Prop where
  anchor : InScope S i R
  fresh : ∀ k, i ≤ k → S k t

theorem Free.up (h : Free S t i) (e : i ≤ j) : Free S t j :=
  ⟨raiseScope h.anchor e,fun _ g => h.fresh _ (Nat.le_trans e g)⟩

structure Run [View α] (S : Zone) (i : Nat) (p : Build α k) : Prop where
  grows : i ≤ (p i).next
  rows : InScope S (p i).next (p i).rows
  out : InScope S (p i).next (p i).value

theorem pureRun [View α] {x : α} (h : InScope S i x) : Run S i (done x) :=
  ⟨Nat.le_refl _,True.intro,h⟩

theorem bindRun [View α] [View β] {p : Build α k} {f : α → Build β l}
    (hp : Run S i p) (hf : ∀ j, i ≤ j → ∀ x, InScope S j x → Run S j (f x)) :
    Run S i (seqB p f) := by
  have q := hf _ hp.grows _ hp.out
  exact ⟨Nat.le_trans hp.grows q.grows,app (raiseScope hp.rows q.grows) q.rows,q.out⟩

theorem resetRun [View α] {p : Build α k} {e : k = l} (h : Run S i p) :
    Run S i (resetCost p e) := ⟨h.grows,h.rows,h.out⟩

theorem stepRun [View α] {p : Nat → α → Build α k} {x : α} {n : Nat}
    (hx : InScope S i x)
    (f : ∀ m j, i ≤ j → ∀ a, InScope S j a → Run S j (p m a)) :
    Run S i (steps p x n) := by
  induction n with
  | zero => exact pureRun hx
  | succ n ih => exact bindRun (f:=p n) ih (f n)

theorem eachRun [View β] {F : α → Prop} {p : α → Build β 0} {xs : List α}
    (h : Every F xs) (f : ∀ x, F x → ∀ j, i ≤ j → Run S j (p x)) :
    Run S i (eachA p xs) := by
  induction xs generalizing i with
  | nil => exact pureRun True.intro
  | cons x xs ih =>
    rw [eachA]
    apply bindRun (f x h.left i (Nat.le_refl _))
    intro j ij a ha
    apply bindRun (ih (i:=j) h.right (fun y hy k jk => f y hy k (Nat.le_trans ij jk)))
    intro k jk b hb
    exact pureRun ⟨raiseScope ha jk,hb⟩

theorem everyTrue (xs : List α) : Every (fun _ => True) xs := by
  induction xs with
  | nil => exact True.intro
  | cons _ _ ih => exact ⟨True.intro,ih⟩

theorem repeatRun [View β] {p : α → Build β 0} {xs : List α}
    (f : ∀ x j, i ≤ j → Run S j (p x)) : Run S i (eachA p xs) :=
  eachRun (everyTrue xs) (fun x _ => f x)

theorem forRun {F : α → Prop} {p : α → Build Unit 0} {xs : List α}
    (h : Every F xs) (f : ∀ x, F x → ∀ j, i ≤ j → Run S j (p x)) :
    Run S i (forA xs p) :=
  bindRun (f:=fun _ => done ()) (eachRun h f) (fun _ _ _ _ => pureRun True.intro)

theorem flipScope {x : Wire} (h : InScope S i x) (b : Bool) : InScope S i (flipIf x b) := by
  cases b <;> exact h

theorem tableScope (f : Op2) {x y z : Wire}
    (a : InScope S i x) (b : InScope S i y) (c : InScope S i z) :
    InScope S i (table f x y z) := by
  have row (u v : Bool) : InScope S i (forbidden f x y z u v) :=
    ⟨flipScope a u,flipScope b v,flipScope c _⟩
  exact ⟨row false false,row false true,row true false,row true true,True.intro⟩

theorem labelRun (h : Free S true i) : Run S i label := by
  have a : InScope S (i+1) (plain i) := ⟨Nat.lt_succ_self _,h.fresh _ (Nat.le_refl _)⟩
  exact ⟨Nat.le_succ _,⟨⟨a,a,raiseScope h.anchor (Nat.le_succ _)⟩,True.intro⟩,a⟩

theorem specialRun (h : Free S false i) : Run S i special := by
  have a : InScope S (i+1) (aux i) := ⟨Nat.lt_succ_self _,h.fresh _ (Nat.le_refl _)⟩
  exact ⟨Nat.le_succ _,⟨⟨a,a,raiseScope h.anchor (Nat.le_succ _)⟩,True.intro⟩,a⟩

theorem binaryRun (h : Free S true i) (f : Op2) {x y : Wire}
    (a : InScope S i x) (b : InScope S i y) : Run S i (binary f x y) := by
  unfold binary
  apply bindRun (labelRun h)
  intro j ij z hz
  exact ⟨Nat.le_refl _,tableScope f (raiseScope a ij) (raiseScope b ij) hz,hz⟩

theorem forceRun (r : InScope S i R) {x : Wire} (h : InScope S i x) :
    Run S i (force x) := ⟨Nat.le_refl _,⟨⟨h,h,r⟩,⟨h,h,r⟩,True.intro⟩,True.intro⟩

theorem linkRun (r : InScope S i R) {x : Wire} {z : Aux}
    (h : InScope S i x) (g : InScope S i z) : Run S i (link x z) :=
  ⟨Nat.le_refl _,tableScope _ r h (z:=liftA z) g,True.intro⟩

theorem emitRun {x y z : Aux} (a : InScope S i x) (b : InScope S i y) (c : InScope S i z) :
    Run S i (emitA x y z) := ⟨Nat.le_refl _,⟨⟨a,b,c⟩,True.intro⟩,True.intro⟩
#print axioms Free.up
#print axioms pureRun
#print axioms bindRun
#print axioms resetRun
#print axioms stepRun
#print axioms eachRun
#print axioms everyTrue
#print axioms repeatRun
#print axioms forRun
#print axioms flipScope
#print axioms tableScope
#print axioms labelRun
#print axioms specialRun
#print axioms binaryRun
#print axioms forceRun
#print axioms linkRun
#print axioms emitRun
end SatReview.Gen.Names
