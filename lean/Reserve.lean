import Frame
import ScoreScope
namespace SatReview.Gen.Names
variable {g : Env} {i j k : Nat}

def reserve (g : Env) (i j : Nat) : Env := fun n =>
  if n < i then g n else if n < j then false else true

def forest (i : Nat) : Zone := fun n t => t = false ∧ (n = 0 ∨ i ≤ n)

theorem reserveExt (b : Book g i) (ij : i ≤ j) : Ext g i (reserve g i j) j := by
  refine ⟨ij,fun _ h => if_pos h,⟨(if_pos b.pos).trans b.zero,
    Nat.lt_of_lt_of_le b.pos ij,?_⟩⟩
  intro n jn
  unfold reserve
  rw [if_neg (fun e => Nat.not_le_of_gt e (Nat.le_trans ij jn)),
    if_neg (fun e => Nat.not_le_of_gt e jn)]

theorem forestFree (pos : 0 < i) : Free (forest i) false i :=
  ⟨⟨pos,rfl,Or.inl rfl⟩,fun _ e => ⟨rfl,Or.inr e⟩⟩

theorem reserved (b : Book g i) :
    Sub (Under (forest i) j) (Under (localName (reserve g i j) i) j) := by
  intro n t h
  refine ⟨h.left,?_,?_⟩
  · unfold reserve
    rw [h.right.left]
    cases h.right.right with
    | inl e => rw [e,if_pos b.pos,b.zero]
    | inr e => rw [if_neg (fun l => Nat.not_le_of_gt l e),if_pos h.left]
  · exact h.right.right.elim Or.inl (fun e => Or.inr (Or.inr e))

theorem portsFree (b : Book g i) (ij : i ≤ j) : Free (localName (reserve g i j) i) true j :=
  let e := reserveExt b ij
  ⟨⟨e.book.pos,e.book.zero,Or.inl rfl⟩,fun _ jn => ⟨e.book.unused _ jn,Or.inr (Or.inl rfl)⟩⟩

theorem dataRun {S : Zone} (h : Free S true i) {x : Aux} (a : InScope S i x) :
    Run S i (dataBit x) := by
  unfold dataBit
  apply bindRun (labelRun h)
  intro j ij y hy
  apply bindRun (linkRun (h.up ij).anchor hy (raiseScope a ij))
  intro k jk _ _
  exact pureRun (raiseScope hy jk)

theorem portsRun {S : Zone} (h : Free S true i) {p : Constants} {xs : Bus} {u v : Signals}
    (hp : InScope S i p) (a : InScope S i xs) (hu : InScope S i u) (hv : InScope S i v)
    (r : Nat) : Run S i (ports p xs u v r) := by
  unfold ports
  apply stepRun
  · exact True.intro
  intro n j ij acc ha
  unfold port
  apply bindRun (linkRun (h.up ij).anchor (raiseScope (inside a n hp.left) ij)
    (raiseScope (inside hu n (d:=root) h.anchor) ij))
  intro k jk _ _
  have ik := Nat.le_trans ij jk
  apply bindRun (dataRun (h.up ik) (raiseScope (inside hv n (d:=root) h.anchor) ik))
  intro l kl y hy
  exact pureRun ⟨hy,raiseScope ha (Nat.le_trans jk kl)⟩

theorem portsPlain (p : Constants) (xs : Bus) (u v : Signals) (r i : Nat) :
    Every (fun x : Wire => x.plain = true) (ports p xs u v r i).value := by
  induction r with
  | zero => exact True.intro
  | succ r ih => exact ⟨rfl,ih⟩

theorem publicPorts {xs : Bus} (h : InScope (localName g i) j xs)
    (q : Every (fun x : Wire => x.plain = true) xs) : InScope (publicName g) j xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨⟨h.left.left,h.left.right.left,Or.inr q.left⟩,ih h.right q.right⟩

theorem feeWindow (pi : 0 < i) (ij : i ≤ j) (a : Env) (x : Wire)
    (h : sees (Under (localName (reserve g i j) i) k) x) :
    throughFee a j x = throughFee a i x + treeFee a x := by
  unfold throughFee
  cases Nat.lt_or_ge x.id i with
  | inl lt =>
    have p : sees (Under (publicName (reserve g i j)) k) x := by
      refine ⟨h.left,h.right.left,?_⟩
      cases h.right.right with
      | inl e => exact Or.inl e
      | inr e => exact Or.inr (e.elim (fun t => t) (fun e => False.elim (Nat.not_le_of_gt lt e)))
    rw [if_pos (Nat.lt_of_lt_of_le lt ij),if_pos lt,publicZero _ _ _ _ p,Nat.add_zero]
  | inr ge =>
    have ne : ¬ x.id < i := fun l => Nat.not_le_of_gt l ge
    have e := h.right.left
    unfold reserve at e
    rw [if_neg ne] at e
    rw [if_neg ne,Nat.zero_add]
    unfold treeFee
    cases Nat.lt_or_ge x.id j with
    | inl lt =>
      rw [if_pos lt] at e
      rw [if_pos lt,← e]
      have pos : 0 < x.id := Nat.lt_of_lt_of_le pi ge
      have nz : x.id ≠ 0 := fun z => Nat.lt_irrefl 0 (by rw [z] at pos; exact pos)
      rw [if_neg nz]
      rfl
    | inr le =>
      have no : ¬ x.id < j := fun l => Nat.not_le_of_gt l le
      rw [if_neg no] at e
      rw [if_neg no,← e]
      rfl
#print axioms reserveExt
#print axioms forestFree
#print axioms reserved
#print axioms portsFree
#print axioms dataRun
#print axioms portsRun
#print axioms portsPlain
#print axioms publicPorts
#print axioms feeWindow
end SatReview.Gen.Names
