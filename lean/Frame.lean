import Charges
import ArithmeticScope
namespace SatReview.Gen.Names
-- Future positions default to ordinary until reserved for a tree.
structure Book (g : Env) (i : Nat) : Prop where
  zero : g 0 = false
  pos : 0 < i
  unused : ∀ k, i ≤ k → g k = true

def publicName (g : Env) : Zone := fun k t => g k = t ∧ (k = 0 ∨ t = true)
def localName (g : Env) (i : Nat) : Zone :=
  fun k t => g k = t ∧ (k = 0 ∨ t = true ∨ i ≤ k)
def tagged (g : Env) : Zone := fun k t => g k = t

variable {g u v : Env} {i j k l m n : Nat} {α β : Type}

structure Ext (g : Env) (i : Nat) (u : Env) (j : Nat) : Prop where
  grows : i ≤ j
  same : preserve g u i
  book : Book u j

theorem Book.free (h : Book g i) : Free (publicName g) true i :=
  ⟨⟨h.pos,h.zero,Or.inl rfl⟩,fun k e => ⟨h.unused k e,Or.inr rfl⟩⟩

theorem Book.later (h : Book g i) (ij : i ≤ j) : Ext g i g j :=
  ⟨ij,fun _ _ => rfl,⟨h.zero,Nat.lt_of_lt_of_le h.pos ij,fun k e => h.unused k (Nat.le_trans ij e)⟩⟩

theorem Ext.thenExt (e : Ext g i u j) (f : Ext u j v k) : Ext g i v k :=
  ⟨Nat.le_trans e.grows f.grows,
    fun a b => (f.same a (Nat.lt_of_lt_of_le b e.grows)).trans (e.same a b),f.book⟩

theorem Ext.carry [View α] (e : Ext g i u j) {x : α} (h : InScope (publicName g) i x) :
    InScope (publicName u) j x :=
  View.move (S:=Under (publicName g) i) (T:=Under (publicName u) j)
    (fun k _ a => ⟨Nat.lt_of_lt_of_le a.left e.grows,(e.same k a.left).trans a.right.left,
      a.right.right⟩) h

theorem Ext.older (e : Ext u j v k) (i : Nat) :
    Sub (Under (localName u i) j) (Under (localName v i) k) :=
  fun a _ p => ⟨Nat.lt_of_lt_of_le p.left e.grows,(e.same a p.left).trans p.right.left,
    p.right.right⟩

theorem includePublic (g : Env) (i j : Nat) :
    Sub (Under (publicName g) j) (Under (localName g i) j) :=
  fun _ _ p => ⟨p.left,p.right.left,
    p.right.right.elim Or.inl (fun e => Or.inr (Or.inl e))⟩

theorem includeLater (g : Env) (k : Nat) (ij : i ≤ j) :
    Sub (Under (localName g j) k) (Under (localName g i) k) :=
  fun _ _ p => ⟨p.left,p.right.left,p.right.right.elim Or.inl
    (fun e => Or.inr (e.elim Or.inl (fun l => Or.inr (Nat.le_trans ij l))))⟩

def Pass [View α] (g : Env) (i : Nat) (p : Build α k) (n : Nat) :=
  ∃ u, Ext g i u (p i).next ∧
    InScope (localName u i) (p i).next (p i).rows ∧
    InScope (publicName u) (p i).next (p i).value ∧
    ∀ a, valid a (p i).rows → bill (treeFee a) (p i).rows ≤ n

theorem publicZero (g a : Env) (i : Nat) (x : Wire)
    (h : sees (Under (publicName g) i) x) : treeFee a x = 0 := by
  unfold treeFee
  cases h.right.right with
  | inl e => rw [if_pos e]; cases x.plain <;> rfl
  | inr e => rw [if_pos e]

theorem plainPass [View α] {p : Build α k} (b : Book g i)
    (r : Run (publicName g) i p) : Pass g i p 0 :=
  ⟨g,b.later r.grows,View.move (includePublic g i _) r.rows,r.out,
   fun a _ => Nat.le_of_eq (billZero r.rows (publicZero g a _))⟩

theorem chainPass [View α] [View β] {p : Build α k} {f : α → Build β l}
    (h : Pass g i p m) (t : ∀ u j, Ext g i u j → ∀ x, InScope (publicName u) j x →
      Pass u j (f x) n) : Pass g i (seqB p f) (m+n) := by
  cases h with
  | intro u hu =>
    let q := f (p i).value (p i).next
    cases t u _ hu.left _ hu.right.right.left with
    | intro v hv =>
      have left : InScope (localName v i) q.next (p i).rows :=
        View.move (hv.left.older i) hu.right.left
      have right : InScope (localName v i) q.next q.rows :=
        View.move (includeLater v _ hu.left.grows) hv.right.left
      refine ⟨v,hu.left.thenExt hv.left,app left right,hv.right.right.left,?_⟩
      intro a ha
      have z := (validSeq a p f i).mp ha
      exact Nat.le_trans (Nat.le_of_eq (billJoin (treeFee a) (p i).rows q.rows))
        (Nat.add_le_add (hu.right.right.right a z.left) (hv.right.right.right a z.right))

theorem beforePass [View α] [View β] {p : Build α k} {f : α → Build β l}
    (b : Book g i) (r : Run (publicName g) i p)
    (t : ∀ j, i ≤ j → ∀ x, InScope (publicName g) j x → Pass g j (f x) n) :
    Pass g i (seqB p f) n := by
  cases t _ r.grows _ r.out with
  | intro v hv =>
    let q := f (p i).value (p i).next
    have left : InScope (localName v i) q.next (p i).rows :=
      View.move (hv.left.older i) (View.move (includePublic g i _) r.rows)
    have right : InScope (localName v i) q.next q.rows :=
      View.move (includeLater v _ r.grows) hv.right.left
    refine ⟨v,(b.later r.grows).thenExt hv.left,app left right,hv.right.right.left,?_⟩
    intro a ha
    have z := (validSeq a p f i).mp ha
    have eq := billJoin (treeFee a) (p i).rows q.rows
    rw [billZero r.rows (publicZero g a _),Nat.zero_add] at eq
    exact Nat.le_trans (Nat.le_of_eq eq) (hv.right.right.right a z.right)
#print axioms Book.free
#print axioms Book.later
#print axioms Ext.thenExt
#print axioms Ext.carry
#print axioms Ext.older
#print axioms includePublic
#print axioms includeLater
#print axioms publicZero
#print axioms plainPass
#print axioms chainPass
#print axioms beforePass
end SatReview.Gen.Names
