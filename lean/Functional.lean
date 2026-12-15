import HistoryValue
namespace SatReview.Gen.Hist
open Names
variable {α β : Type} {i j k l : Nat} {S : Zone} {a b : Env}

def allNames : Zone := fun _ _ => True
theorem available (pos : 0 < i) (t : Bool) : Free allNames t i :=
  ⟨⟨pos,True.intro⟩,fun _ _ => True.intro⟩

theorem stableRows {rs : Rows} (h : InScope S i rs) (u : preserve a b i)
    (ok : valid a rs) : valid b rs := by
  induction rs with
  | nil => exact True.intro
  | cons c cs ih =>
    refine ⟨?_,ih h.right ok.right⟩
    unfold value
    rw [oldWire _ _ _ u c.x h.left.left.left,oldWire _ _ _ u c.y h.left.right.left.left,
        oldWire _ _ _ u c.z h.left.right.right.left]
    exact ok.left

theorem stableWord {xs : Bus} (h : InScope S i xs) (u : preserve a b i) :
    unsigned b xs = unsigned a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [unsigned,unsigned,oldWire _ _ _ u x h.left.left,ih h.right]

structure Det [View α] (S : Zone) (i : Nat) (c : Build α k) : Prop where
  run : Run S i c
  existsFor : ∀ a, ∃ b, preserve a b i ∧ valid b (c i).rows
  unique : ∀ a b, valid a (c i).rows → valid b (c i).rows →
    preserve a b i → preserve a b (c i).next

theorem pureDet [View α] {x : α} (h : InScope S i x) : Det S i (done x) :=
  ⟨pureRun h,fun a => ⟨a,fun _ _ => rfl,True.intro⟩,fun _ _ _ _ e => e⟩

theorem resetDet [View α] {c : Build α k} {e : k = l}
    (h : Det S i c) : Det S i (resetCost c e) :=
  ⟨resetRun h.run,h.existsFor,h.unique⟩

theorem bindDet [View α] [View β] {c : Build α k} {f : α → Build β l}
    (p : Det S i c) (q : ∀ j, i ≤ j → ∀ x, InScope S j x → Det S j (f x)) :
    Det S i (seqB c f) := by
  have next := q _ p.run.grows _ p.run.out
  refine ⟨bindRun p.run (fun j e x h => (q j e x h).run),?_,?_⟩
  · intro a
    cases p.existsFor a with
    | intro b hb =>
      cases next.existsFor b with
      | intro v hv =>
        exact ⟨v,keepBoth hb.left (keepTo hv.left p.run.grows),
          (validSeq v c f i).mpr ⟨stableRows p.run.rows hv.left hb.right,hv.right⟩⟩
  · intro a b ha hb e
    have u := (validSeq a c f i).mp ha
    have v := (validSeq b c f i).mp hb
    exact next.unique a b u.right v.right (p.unique a b u.left v.left e)

theorem stepDet [View α] {c : Nat → α → Build α k} {x : α} {n : Nat}
    (hx : InScope S i x)
    (f : ∀ m j, i ≤ j → ∀ z, InScope S j z → Det S j (c m z)) :
    Det S i (steps c x n) := by
  induction n with
  | zero => exact pureDet hx
  | succ n ih => exact bindDet (f:=c n) ih (f n)

theorem oneNew [View α] {c : Build α k}
    (r : Run S i c) (e : (c i).next = i+1) (f : Env → Bool)
    (old : ∀ a b, preserve a b i → f b = f a)
    (iff : ∀ a, valid a (c i).rows ↔ a i = f a) : Det S i c := by
  refine ⟨r,?_,?_⟩
  · intro a
    let b := install a i (fun _ => f a)
    have h : preserve a b i := fun j hj => if_pos hj
    exact ⟨b,h,(iff b).mpr ((installed a i (fun _ => f a) 0).trans (old a b h).symm)⟩
  · intro a b ha hb h
    rw [e]
    exact keepNext h (((iff b).mp hb).trans ((old a b h).trans ((iff a).mp ha).symm))

theorem binaryDet (h : Free S true i) (f : Op2) {x y : Wire}
    (hx : InScope S i x) (hy : InScope S i y) : Det S i (binary f x y) := by
  apply oneNew (binaryRun h f hx hy) rfl (fun a => f (readW a x) (readW a y))
  · intro a b e
    rw [oldWire _ _ _ e x hx.left,oldWire _ _ _ e y hy.left]
  · exact fun a => binaryRule a f x y i
#print axioms available
#print axioms stableRows
#print axioms stableWord
#print axioms pureDet
#print axioms resetDet
#print axioms bindDet
#print axioms stepDet
#print axioms oneNew
#print axioms binaryDet
end SatReview.Gen.Hist
