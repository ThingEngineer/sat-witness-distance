import StartMeaning
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
theorem labelsLen (e : Nat) : (labels e).length = e ∧ (Emit.expand (labels e)).length = e := by
  induction e with
  | zero => exact ⟨rfl,rfl⟩
  | succ e ih =>
    rw [labels,lenCat,expandJoin,lenCat,ih.left,ih.right]
    exact ⟨rfl,rfl⟩

theorem adderLen (e v k : Nat) :
    (adder e v k).length = 5*k ∧ (Emit.expand (adder e v k)).length = 25*k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [adder,lenCat,expandJoin,lenCat,ih.left,ih.right,Nat.mul_succ,Nat.mul_succ 25]
    exact ⟨rfl,rfl⟩

theorem prefixLen (e v : Nat) :
    (initialPart e v).length = e+4+5*(e+3)+1 ∧
    (Emit.expand (initialPart e v)).length = e+6+25*(e+3)+2 := by
  have a := labelsLen e
  have b := adderLen e v (widthOf e)
  rw [initialPart,expandJoin,expandJoin,expandJoin]
  repeat rw [lenCat]
  rw [a.left,a.right,b.left,b.right]
  exact ⟨rfl,rfl⟩

theorem prefixCount (e v : Nat) :
    (initialPart e v).length = 6*e+20 ∧
    (Emit.expand (initialPart e v)).length = 26*e+83 ∧
    lengthID e = 6*e+18 := by
  have h (n : Nat) : e + n*e = (1+n)*e := by rw [Rank.addProduct,Nat.one_mul]
  have p := prefixLen e v
  rw [p.left,p.right,lengthID,freshAt,widthOf,Nat.mul_add,Nat.mul_add 25,Nat.add_assoc e 4,
    Nat.add_left_comm 4,Nat.add_assoc e 6,Nat.add_left_comm 6,Nat.add_assoc e 3,Nat.add_left_comm 3,
    ← Nat.add_assoc e,← Nat.add_assoc e,← Nat.add_assoc e,h 5,h 25]
  exact ⟨rfl,rfl,rfl⟩
#print axioms labelsLen
#print axioms adderLen
#print axioms prefixLen
#print axioms prefixCount
end SatReview.Gen.Hist.VM.Start
