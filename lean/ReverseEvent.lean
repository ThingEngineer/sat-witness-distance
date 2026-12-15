import OutputLawRisk
namespace SatReview.Gen.Hist.VM.Reverse
open Names Iso Aff
theorem countLower {E : Bits → Prop} {k t : Nat} (h : Tally t E k)
    (f : Event) (a : ∀ b, f b = true → E b) :
    coinTotal t (fun b => bit (f b)) ≤ k := by
  induction t generalizing E k f with
  | zero =>
    rw [Tally] at h
    rw [coinTotal]
    cases e : f [] with
    | false => exact Nat.zero_le _
    | true =>
      cases h with
      | inl p => rw [p.right]; exact Nat.le_refl _
      | inr p => exact False.elim (p.left (a [] e))
  | succ t ih =>
    rw [Tally] at h
    cases h with
    | intro i u =>
      cases u with
      | intro j v =>
        rw [v.right.right,coinTotal]
        exact Nat.add_le_add (ih v.left (fun b => f (false::b)) (fun _ => a _))
          (ih v.right.left (fun b => f (true::b)) (fun _ => a _))

theorem certified (m : Program) {n : Nat} (g : CNF n) (D : Nat)
    (h : D*failures (fuel m (putCNF g []))
      (fun b => eval (readBit (run m (putCNF g []) b).snd) g) ≤ tapes (fuel m (putCNF g []))) :
    Meets m n g D := by
  let x := putCNF g []
  let t := fuel m x
  let f := fun b => eval (readBit (run m x b).snd) g
  cases successCount g (fun b => output m x b n) t with
  | intro k a =>
    cases Nat.le.dest (tallyBound _ _ _ a) with
    | intro r e =>
      refine ⟨k,r,a,e,?_⟩
      have l := countLower a f (SelfReduce.outputClose m g)
      have p : r ≤ failures t f := by
        apply Hist.plusCancel (a:=k)
        rw [e,← totalTapes t f]
        exact Nat.add_le_add_right l _
      exact Nat.le_trans (Nat.mul_le_mul_left D p) h
#print axioms countLower
#print axioms certified
end SatReview.Gen.Hist.VM.Reverse
