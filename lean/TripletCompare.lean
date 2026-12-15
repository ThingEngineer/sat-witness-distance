import TripletBit
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem scan (d k t a b c : Nat) (f v : Bool) (s : Bits) (r : Bank) :
    ∃ u : Bool, (u = true ↔ v = true ∧ eqWord k t a b c) ∧
      Forge.Walk d 6 body k
        (desk f v (Direct.word k t) (Direct.word k a) (Direct.word k b)
          (frame (Direct.word k c) s) r)
        (desk f u [] [] [] (false::s) r) := by
  induction k generalizing t a b c v with
  | zero =>
    exact ⟨v,⟨fun h => ⟨h,rfl⟩,fun h => h.left⟩,Forge.Walk.nil _ _ _ _⟩
  | succ k ih =>
    let m := matchesBit (digit t 0) (digit a 0) (digit b 0) (digit c 0)
    cases ih (t/2) (a/2) (b/2) (c/2) (v && m) with
    | intro u h =>
      refine ⟨u,?_,?_⟩
      · have e (x y : Bool) : (x && y) = true ↔ x = true ∧ y = true := by
          cases x <;> cases y <;> decide
        have z := eqStep k t a b c
        constructor
        · intro w
          have p := h.left.mp w
          have q := (e v m).mp p.left
          exact ⟨q.left,z.mpr ⟨q.right,p.right⟩⟩
        · intro w
          have p := z.mp w.right
          exact h.left.mpr ⟨(e v m).mpr ⟨w.left,p.left⟩,p.right⟩
      · rw [Character.wordStep,Character.wordStep,Character.wordStep,Character.wordStep]
        have p := (Triplet.one d f v (digit t 0) (digit a 0) (digit b 0) (digit c 0)
          (Direct.word k (t/2)) (Direct.word k (a/2)) (Direct.word k (b/2))
          (frame (Direct.word k (c/2)) s) r).append h.right
        rw [Nat.add_comm 1] at p
        exact p
theorem equal {k t : Nat} (a b c : Nat) (l : t < 2^k) :
    eqWord k t a b c ↔ t = Triplet.sum k a b c := by
  constructor
  · intro h
    have u : Triplet.sum k a b c < 2^k := Walsh.joinBound _ _ _
    exact (Direct.wordVal k t l).symm.trans ((congrArg Selector.val h).trans (Direct.wordVal _ _ u))
  · intro h; rw [h]; rfl
#print axioms scan
#print axioms equal
end SatReview.Gen.Hist.VM.Triplet
