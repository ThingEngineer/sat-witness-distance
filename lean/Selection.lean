import Leaves
namespace SatReview.Gen

def wordOf (r t : Nat) := (List.range r).map (digit t)
def rootsRead (a : Env) (xs : Signals) := xs.map (active a)

-- Factor the actual selection rows at their allocation boundaries.
def st (r i : Nat) :=
  tree r true (allocateLeaves r i).value (allocateLeaves r i).next
def ia (r i : Nat) :=
  eachA (column r (allocateLeaves r i).value (fun j => j)) (List.range r) (st r i).next
def da (r i : Nat) (d : List Nat) :=
  eachA (column r (allocateLeaves r i).value (fun j => d.getD j 0)) (List.range r) (ia r i).next

def checkedSelection (a : Env) (r i : Nat) (d : List Nat) :=
  valid a (st r i).rows ∧ active a (st r i).value = true ∧
    valid a (ia r i).rows ∧ valid a (da r i d).rows

theorem selectParts (a : Env) (r i : Nat) (d : List Nat) :
    valid a (selection r d i).rows ↔ checkedSelection a r i d := by
  let u := (st r i).value
  let j := (st r i).next
  have h : valid a (selection r d i).rows ↔
      valid a (allocateLeaves r i).rows ∧ valid a (st r i).rows ∧
      valid a (emitA (inv u) root root j).rows ∧
      valid a (emitA u (inv root) (inv root) j).rows ∧
      valid a (ia r i).rows ∧ valid a (da r i d).rows ∧ True := by
    unfold selection
    apply peel
    apply peel
    apply peel
    apply peel
    apply peel
    apply validSeq
  have pin := (validSeq a (emitA (inv u) root root)
    (fun _ => emitA u (inv root) (inv root)) j).symm.trans (rootPin a u j)
  constructor
  · intro p
    have q := (h.mp p).right
    exact ⟨q.left,pin.mp ⟨q.right.left,q.right.right.left⟩,
      q.right.right.right.left,q.right.right.right.right.left⟩
  · intro p
    have q := pin.mpr p.right.left
    exact h.mpr ⟨(leafNames r i).trivial a,p.left,q.left,q.right,p.right.right.left,
      p.right.right.right,True.intro⟩

structure SelectionLaw (r i : Nat) (d : List Nat) (p : Batch (Signals × Signals) 0) : Prop where
  grows : i ≤ p.next
  earlyIn : early p.value.fst p.next
  earlyOut : early p.value.snd p.next
  stable : ∀ a b, valid a p.rows → preserve a b p.next → valid b p.rows
  existsAt : ∀ a t, t < 2^r → ∃ b, preserve a b i ∧ valid b p.rows ∧
    hot b (allocateLeaves r i).value t
  index : ∀ a, valid a p.rows → ∃ t, hot a (allocateLeaves r i).value t
  output : ∀ a t, valid a p.rows → hot a (allocateLeaves r i).value t →
    rootsRead a p.value.fst = wordOf r t ∧
    rootsRead a p.value.snd = wordOf r (d.getD t 0)
  unique : ∀ a b t, valid a p.rows → valid b p.rows → preserve a b i →
    hot a (allocateLeaves r i).value t → hot b (allocateLeaves r i).value t → preserve a b p.next

theorem selectionLaw (r i : Nat) (d : List Nat) (pos : 0 < i) :
    SelectionLaw r i d (selection r d i) := by
  let l := allocateLeaves r i
  let t := st r i
  let x := ia r i
  let y := da r i d
  have hl : Fresh i (2^r) l := leafNames r i
  have lo : i ≤ l.next := by rw [hl.next]; exact Nat.le_add_right _ _
  have pl := Nat.lt_of_lt_of_le pos lo
  have ht : Layer true l.next l.value t.next [t.value] t.rows :=
    treeLaw true r l.value l.next pl hl.before hl.len
  have hx : Columns l.value (fun j => j) (List.range r) t.next x :=
    allColumns r _ _ _ _ (Nat.lt_of_lt_of_le pl ht.grows) (earlier _ hl.before ht.grows) hl.len
  have hy : Columns l.value (fun j => d.getD j 0) (List.range r) x.next y :=
    allColumns r _ _ _ _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le pl ht.grows) hx.grows)
      (earlier _ hl.before (Nat.le_trans ht.grows hx.grows)) hl.len
  have top (a : Env) (ok : valid a t.rows) :
      active a t.value = true ↔ mass a l.value = 1 :=
    oneLeaf r _ _ _ pl hl.before hl.len ok
  have tx := Nat.le_trans hx.grows hy.grows
  have lx := Nat.le_trans ht.grows hx.grows
  have ly := Nat.le_trans lx hy.grows
  refine ⟨Nat.le_trans lo ly,earlier _ hx.ends hy.grows,hy.ends,?_,?_,?_,?_,?_⟩
  · intro a b ha e
    have h := (selectParts a r i d).mp ha
    have q := ht.stable a b h.left (keepTo e tx)
    have m := (sameMass a b _ _ pl hl.before (keepTo e ly)).trans ((top a h.left).mp h.right.left)
    exact (selectParts b r i d).mpr ⟨q,(top b q).mpr m,
      hx.stable a b h.right.right.left (keepTo e hy.grows),hy.stable a b h.right.right.right e⟩
  · intro a j hj
    cases makeHot i _ j l hl pos hj a with
    | intro b hb =>
      have mb := (massOne b l.value).mpr ⟨j,hb.right⟩
      have sb : mass b l.value ≤ 1 := by rw [mb]; exact Nat.le_refl _
      cases ht.extend b sb with
      | intro c hc =>
        have mc := (sameMass b c _ _ pl hl.before hc.left).trans mb
        cases hx.extend c mc with
        | intro f hf =>
          have mf := (sameMass c f _ _ pl hl.before (keepTo hf.left ht.grows)).trans mc
          cases hy.extend f mf with
          | intro g hg =>
            have cg := keepBoth hf.left (keepTo hg.left hx.grows)
            have bg := keepBoth hc.left (keepTo cg ht.grows)
            have mg := (sameMass b g _ _ pl hl.before bg).trans mb
            have tg := ht.stable c g hc.right cg
            exact ⟨g,keepBoth hb.left (keepTo bg lo),
              (selectParts g r i d).mpr ⟨tg,(top g tg).mpr mg,hx.stable f g hf.right hg.left,hg.right⟩,
              hotStable l.value j _ b g pl hl.before hb.right bg⟩
  · intro a ha
    have h := (selectParts a r i d).mp ha
    exact (massOne a l.value).mp ((top a h.left).mp h.right.left)
  · intro a j ha hj
    have h := (selectParts a r i d).mp ha
    exact ⟨hx.result a j hj h.right.right.left,hy.result a j hj h.right.right.right⟩
  · intro a b j ha hb e ua ub
    have u := (selectParts a r i d).mp ha
    have v := (selectParts b r i d).mp hb
    have s := hotUnique _ _ _ _ hl pos a b ua ub e
    have z := ht.unique a b u.left v.left s
    have w := hx.unique a b u.right.right.left v.right.right.left z
    exact hy.unique a b u.right.right.right v.right.right.right w

#print axioms selectParts
#print axioms selectionLaw
end SatReview.Gen

