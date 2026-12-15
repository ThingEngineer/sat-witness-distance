import SiftJoined
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def live : Bits → Bool
  | [] => false
  | _::_ => true
def prepend (b : Bool) (xs : Bits) := if b || live xs then b::xs else []
def norm : Bits → Bits
  | [] => []
  | b::xs => prepend b (norm xs)
theorem canon (xs : Bits) : tidy (norm xs) ∧ Selector.val (norm xs) = Selector.val xs := by
  induction xs with
  | nil => exact ⟨True.intro,rfl⟩
  | cons b xs ih =>
    rw [norm,valCons b xs,← ih.right]
    have l := ih.left
    cases e : norm xs with
    | nil =>
      cases b with
      | false => exact ⟨True.intro,rfl⟩
      | true => exact ⟨⟨True.intro,fun _ => rfl⟩,rfl⟩
    | cons y ys =>
      rw [e] at l
      cases b <;> exact ⟨⟨l,fun h => by cases h⟩,rfl⟩
theorem joinValue (a b : Bits) :
    Selector.val (a++b) = Selector.val a + 2^a.length * Selector.val b := by
  induction a with
  | nil => exact ((Nat.zero_add _).trans (Nat.one_mul _)).symm
  | cons x xs ih =>
    rw [List.cons_append,valCons,ih,valCons,Nat.mul_add,Nat.add_assoc,
        List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,Rank.reassoc]
theorem cut {w : Nat} {x : Bits} (h : w ≤ x.length) (l : tidy x) :
    ∃ a b : Bits, x = a++b ∧ a.length = w ∧ tidy b := by
  induction w generalizing x with
  | zero => exact ⟨[],x,rfl,rfl,l⟩
  | succ w ih =>
    cases x with
    | nil => cases h
    | cons x xs =>
      match ih (x:=xs) (Nat.le_of_succ_le_succ h) l.left with
      | ⟨a,b,e,g,t⟩ => exact ⟨x::a,b,congrArg (List.cons x) e,congrArg Nat.succ g,t⟩
#print axioms canon
#print axioms joinValue
#print axioms cut
end SatReview.Gen.Hist.VM.Revise
