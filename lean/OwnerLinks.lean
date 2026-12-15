import CirclePath
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {d : Option (Fin n)} {P : Fin n → Prop}

def sameLabel (K : Fin n → Nat) (d : Option (Fin n)) (P : Fin n → Prop) :=
  ∀ i j, K i = K j → present d i → present d j → (P i ↔ P j)

theorem sameOwner (xs : Bus) {d : Option (Fin xs.length)} {P : Fin xs.length → Prop}
    (u : shaped d P (allCycles xs)) : sameLabel (ownerKey xs) d P := by
  intro i j eq
  let a := groupArray xs
  let k := ownerKey xs j
  have z : j ∈ bucket a k := (bucketExact xs k j).mpr rfl
  have size : k < a.size := by
    cases Nat.lt_or_ge k a.size with
    | inl l => exact l
    | inr l =>
      rw [bucket,getFar a.data k l] at z
      cases z
  have l := partCycle _ _ (extractBucket a k size)
  exact linkedCycle _ (u.sub l) i ((bucketExact xs k i).mpr eq) j z

def grounded (K : Fin n → Nat) (d : Option (Fin n)) (P : Fin n → Prop) (r : Nat) :=
  ∃ i j, K i = r ∧ K j = 0 ∧ present d i ∧ present d j ∧ (P i ↔ P j)

theorem viaGround {K : Fin n → Nat} (e : sameLabel K d P)
    (f : ∀ i, K i ≠ 0 → grounded K d P (K i)) (i j : Fin n)
    (pi : present d i) (pj : present d j) : P i ↔ P j := by
  have get : ∀ v, present d v → ∃ k, K k = 0 ∧ present d k ∧ (P v ↔ P k) := by
    intro v l
    cases decEq (K v) 0 with
    | isTrue t => exact ⟨v,t,l,Iff.rfl⟩
    | isFalse t =>
      cases f v t with
      | intro a ha =>
        cases ha with
        | intro b r =>
          exact ⟨b,r.right.left,r.right.right.right.left,
            Iff.trans (e v a r.left.symm l r.right.right.left) r.right.right.right.right⟩
  cases get i pi with
  | intro a x =>
    cases get j pj with
    | intro b y =>
      exact Iff.trans x.right.right (Iff.trans
        (e a b (x.left.trans y.left.symm) x.right.left y.right.left) y.right.right.symm)

def contact (k : Nat) (c : Row) :=
  (key c.x = k ∨ key c.y = k ∨ key c.z = k) ∧
  (key c.x = 0 ∨ key c.y = 0 ∨ key c.z = 0)

theorem oneCopy {K : Fin n → Nat} {k : Nat} {r : Row} {a b c : Lit n}
    (l : linked d P [a.idx,b.idx,c.idx]) (x : K a.idx = key r.x)
    (y : K b.idx = key r.y) (z : K c.idx = key r.z)
    (pa : present d a.idx) (pb : present d b.idx) (pc : present d c.idx)
    (e : contact k r) : grounded K d P k := by
  have pick : ∀ t, key r.x = t ∨ key r.y = t ∨ key r.z = t →
      ∃ i, i ∈ [a.idx,b.idx,c.idx] ∧ K i = t ∧ present d i := by
    intro t h
    cases h with
    | inl u => exact ⟨_,List.Mem.head _,x.trans u,pa⟩
    | inr u =>
      cases u with
      | inl v => exact ⟨_,List.Mem.tail _ (List.Mem.head _),y.trans v,pb⟩
      | inr v => exact ⟨_,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),z.trans v,pc⟩
  cases pick k e.left with
  | intro i u =>
    cases pick 0 e.right with
    | intro j v =>
      exact ⟨i,j,u.right.left,v.right.left,u.right.right,v.right.right,
        l i u.left j v.left u.right.right v.right.right⟩
#print axioms sameOwner
#print axioms viaGround
#print axioms oneCopy
end SatReview.Gen.Hist
