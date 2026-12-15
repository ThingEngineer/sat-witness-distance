import EmitCombine
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def sizeOfRow (a : Row) := fieldCost a.x + (fieldCost a.y + fieldCost a.z)
def massRows : Rows → Nat
  | [] => 0
  | a::rs => sizeOfRow a + massRows rs

theorem massJoin (rs ts : Rows) : massRows (rs++ts) = massRows rs + massRows ts := by
  induction rs with
  | nil => exact (Nat.zero_add _).symm
  | cons a rs ih => rw [List.cons_append,massRows,ih,massRows,Nat.add_assoc]

structure Within (v : Args) (m : Nat) : Prop where
  a : fieldCost v.a ≤ m
  b : fieldCost v.b ≤ m
  c : fieldCost v.c ≤ m
  z : fieldCost v.z ≤ m

theorem Within.raise {v : Args} {n m : Nat} (h : Within v n) (l : n ≤ m) : Within v m :=
  ⟨Nat.le_trans h.a l,Nat.le_trans h.b l,Nat.le_trans h.c l,Nat.le_trans h.z l⟩

theorem rowSize (a : Row) {n : Nat} (h : sizeOfRow a ≤ n) :
    Within ⟨a.x,a.y,a.z,R⟩ n := by
  have x := Nat.le_trans (Nat.le_add_right _ _) h
  have z := Nat.le_trans (Nat.le_add_left _ _) h
  exact ⟨x,Nat.le_trans (Nat.le_add_right _ _) z,Nat.le_trans (Nat.le_add_left _ _) z,
    Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) x⟩

theorem headSize (a : Row) (rs : Rows) :
    Within ⟨a.x,a.y,a.z,R⟩ (massRows (a::rs)) :=
  rowSize a (Nat.le_add_right _ _)

theorem dropSize (a : Row) (rs : Rows) :
    massRows rs ≤ massRows (a::rs) := Nat.le_add_left _ _
#print axioms massJoin
#print axioms Within.raise
#print axioms rowSize
#print axioms headSize
#print axioms dropSize
end SatReview.Gen.Hist.VM.Emit
