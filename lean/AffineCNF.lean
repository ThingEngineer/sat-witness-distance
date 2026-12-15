import ParityChain
namespace SatReview.Gen.Hist.Iso
open Names
def vars (n : Nat) : Nat → Nat
  | 0 => n
  | j+1 => vars n j+n+1

theorem grows (n j : Nat) : n ≤ vars n j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_succ _))

theorem variables (n j : Nat) : vars n j = n+(n+1)*j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [vars,ih,Nat.mul_succ,Nat.add_assoc, Nat.add_assoc]

variable {n : Nat}
def encode (g : CNF n) : (j : Nat) → Bits → CNF (vars n j)
  | 0,_ => g
  | j+1,b => addRow (encode g j (b.drop (n+1))) (grows n j) (b.take (n+1))

theorem encodeFiber (g : CNF n) (j : Nat) (b : Bits) :
    Fiber n (encode g j b) (surviving g j b) := by
  induction j generalizing b with
  | zero =>
    exact ⟨Nat.le_refl _,fun _ u => ⟨u,rfl⟩,fun a h => ⟨a,h.left,fun _ _ => rfl⟩,
      fun _ _ _ _ h => h⟩
  | succ j ih =>
    have h := addLaw (ih (b.drop (n+1))) (grows n j) (b.take (n+1))
    have s (x y : Bool) : (x && y) = true ↔ x = true ∧ y = true := by
      cases x <;> cases y <;> decide
    refine ⟨grows _ _,?_,?_,h.single⟩
    · intro a l
      have u := h.sound a l
      exact ⟨u.left.left,(s _ _).mpr ⟨u.right,u.left.right⟩⟩
    · intro a p
      have r := (s (row n a (b.take (n+1))) (passes n j (b.drop (n+1)) a)).mp p.right
      exact h.lift a ⟨⟨p.left,r.right⟩,r.left⟩

theorem project {g : CNF n} {j : Nat} {b : Bits} {v : Word (vars n j)}
    (h : Sat (encode g j b) v) : Sat g (trimWord n v) :=
  (finiteSat g _).mpr ((encodeFiber g j b).sound _ h).left

theorem uniqueEncoding {g : CNF n} {j : Nat} {b : Bits}
    (h : isolated n j (indicator g) b = true) : Unique (encode g j b) := by
  have f := encodeFiber g j b
  cases uniqueSource h with
  | intro a u =>
    cases f.lift a u.left with
    | intro c l =>
      refine ⟨_,(finiteSat _ _).mpr l.left,?_⟩
      intro v hv i
      have y := u.right _ (f.sound _ hv)
      have z := f.single c (extend _ v) l.left hv (fun k o => (l.right k o).symm.trans (y k o))
      have e : extend _ v i.val = v i := by unfold extend; rw [dif_pos i.isLt]
      exact (z _ i.isLt).trans e
#print axioms grows
#print axioms variables
#print axioms encodeFiber
#print axioms project
#print axioms uniqueEncoding
end SatReview.Gen.Hist.Iso
