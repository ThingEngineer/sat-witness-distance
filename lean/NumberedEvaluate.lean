import NumberedEncoding
namespace SatReview.Gen.Hist.VM.Numbered
open Names Iso SatReview.Gen.Hist.VM.Tableau SatReview.Gen.Hist.VM.Clauses
def marks (a : Nat → Bool) : Marks :=
  ⟨fun t i => a (name (.ctrl t i)) = true,fun t d k v => a (name (.cell t d k v)) = true⟩

theorem value (a : Nat → Bool) (x : Key) : holds (marks a) x ↔ a (name x) = true := by
  cases x <;> exact Iff.rfl

def hits (a : Nat → Bool) : List Signed → Bool
  | [] => false
  | v::vs => (a (name v.fst) == v.snd) || hits a vs

theorem hitsOk (a : Nat → Bool) {n : Nat} (vs : List Signed) (l : within n vs) :
    clauseEval a (vs.map (literal n)) = hits a vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map,clauseEval,index v (l v (.head _)),ih (fun x e => l x (.tail _ e))]
    rfl

theorem logic (m : Marks) (a : Nat → Bool)
    (v : ∀ x, holds m x ↔ a (name x) = true) (c : Clauses.Row) :
    hits a (signs c) = true ↔ satisfied m c := by
  have neg (x : Key) : (a (name x) == false) = true ↔ ¬ holds m x := by
    constructor
    · intro h l
      rw [(v x).mp l] at h
      cases h
    intro h
    cases e : a (name x) with
    | false => rfl
    | true => exact False.elim (h ((v x).mpr e))
  have pos (x : Key) : (a (name x) == true) = true ↔ holds m x := by
    apply Iff.trans _ (v x).symm
    cases a (name x) <;> exact Iff.rfl
  have no (x : Key) : holds m x ∨ ¬ holds m x := by
    cases e : a (name x) with
    | true => exact Or.inl ((v x).mpr e)
    | false => exact Or.inr ((neg x).mp (by rw [e]; rfl))
  have alt (b c : Bool) : (b || c) = true ↔ b = true ∨ c = true := by
    cases b with
    | true => exact ⟨fun _ => Or.inl rfl,fun _ => rfl⟩
    | false => exact ⟨fun h => Or.inr h,fun h => h.elim (fun e => by cases e) (fun e => e)⟩
  have last (b : Bool) : (b || false) = true ↔ b = true := by cases b <;> exact Iff.rfl
  cases c with
  | pin x => exact Iff.trans (last _) (pos x)
  | ban x => exact Iff.trans (last _) (neg x)
  | imply x y =>
    apply Iff.trans (alt _ _)
    constructor
    · intro h l
      exact h.elim (fun e => False.elim ((neg x).mp e l)) (fun e => (pos y).mp ((last _).mp e))
    intro h
    exact (no x).elim (fun e => Or.inr ((last _).mpr ((pos y).mpr (h e))))
      (fun e => Or.inl ((neg x).mpr e))
  | fire x y z =>
    apply Iff.trans (alt _ _)
    constructor
    · intro h l k
      cases h with
      | inl e => exact False.elim ((neg x).mp e l)
      | inr e => exact ((alt _ _).mp e).elim (fun b => False.elim ((neg y).mp b k)) (fun b => (pos z).mp ((last _).mp b))
    intro h
    cases no x with
    | inr e => exact Or.inl ((neg x).mpr e)
    | inl l =>
      apply Or.inr
      apply (alt _ _).mpr
      exact (no y).elim (fun k => Or.inr ((last _).mpr ((pos z).mpr (h l k))))
        (fun e => Or.inl ((neg y).mpr e))
  | pick x y z =>
    apply Iff.trans (alt _ _)
    constructor
    · intro h
      cases h with
      | inl e => exact Or.inl ((pos x).mp e)
      | inr e => exact Or.inr (((alt _ _).mp e).elim (fun b => Or.inl ((pos y).mp b)) (fun b => Or.inr ((pos z).mp ((last _).mp b))))
    intro h
    cases h with
    | inl e => exact Or.inl ((pos x).mpr e)
    | inr e => exact Or.inr ((alt _ _).mpr (e.elim (fun b => Or.inl ((pos y).mpr b)) (fun b => Or.inr ((last _).mpr ((pos z).mpr b)))))
#print axioms value
#print axioms hitsOk
#print axioms logic
end SatReview.Gen.Hist.VM.Numbered
