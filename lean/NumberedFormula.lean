import NumberedEvaluate
namespace SatReview.Gen.Hist.VM.Numbered
open Names Iso SatReview.Gen.Hist.VM.Tableau SatReview.Gen.Hist.VM.Clauses
theorem check (m : Marks) (a : Nat → Bool) (v : ∀ x, holds m x ↔ a (name x) = true)
    {n : Nat} (rs : Clauses.Rows) (l : (body rs).length ≤ n) :
    Accept (formula n rs) a ↔ allRows m rs := by
  induction rs with
  | nil => exact ⟨fun _ => True.intro,fun _ => rfl⟩
  | cons r rs ih =>
    have h := room r rs l
    have e : formula n (r::rs) = clause n r::formula n rs := rfl
    unfold Accept
    rw [e,eval,clause,hitsOk a _ h.left]
    have bothTrue (x y : Bool) : (x && y) = true ↔ x = true ∧ y = true := by
      cases x with
      | false => exact ⟨(fun a => by cases a),fun a => a.left⟩
      | true => exact ⟨fun a => ⟨rfl,a⟩,fun a => a.right⟩
    apply Iff.trans (bothTrue _ _)
    exact ⟨fun z => ⟨(logic _ _ v r).mp z.left,(ih h.right).mp z.right⟩,
      fun z => ⟨(logic _ _ v r).mpr z.left,(ih h.right).mpr z.right⟩⟩

def observe (c : Code) (s : Nat → State) : Key → Bool
  | .ctrl t i => decide (i = pc c (s t).pc)
  | .cell t d k v => decide ((stack (s t) d).get? k = v)

def assign (c : Code) (s : Nat → State) (i : Nat) := observe c s (decode i)

theorem recorded (c : Code) (s : Nat → State) (k : Key) :
    holds (honest c s) k ↔ assign c s (name k) = true := by
  rw [assign,leftInverse]
  have aux (p : Prop) [Decidable p] : p ↔ decide p = true :=
    ⟨fun e => decide_eq_true e,fun e => of_decide_eq_true e⟩
  cases k with
  | ctrl t i => exact aux (i = pc c (s t).pc)
  | cell t d i a => exact aux ((stack (s t) d).get? i = a)
#print axioms check
#print axioms recorded
end SatReview.Gen.Hist.VM.Numbered
