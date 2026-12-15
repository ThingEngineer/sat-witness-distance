import SamplingBlock
namespace SatReview.Gen.Hist.VM
open Names
variable {P : Listing} {p : Nat}

theorem Solves.congr {s : Config} {n t : Nat} {f g : Event} (h : Solves P s n t f)
    (e : ∀ b : Bits, b.length = t → f b = g b) : Solves P s n t g := by
  induction h generalizing g with
  | halt a u => exact Solves.halt a (fun b l => (e b l).symm.trans (u b l))
  | lead r _ ih => exact Solves.lead r (ih e)
  | branch a _ ih =>
    exact Solves.branch a (fun v => ih v (fun b l => e (v::b) (congrArg Nat.succ l)))
  | weaken _ l ih => exact (ih e).weaken l

theorem sampleRun (l : Includes P p sampler) (x y : Bits) (d : Nat) (r : Bank)
    (k : Nat) (f : Event) (a : ∀ b : Bits, b.length = d →
      Solves P (drawn (p+7) x (rev y b) r) k 0 (fun _ => f b)) :
    Solves P (drawing p x y d r) (3*d+(1+(2*(d+y.length)+1+k))) d f := by
  induction d generalizing y f with
  | zero =>
    have z := shiftRoute l (take2 (show At sampler 0 (.take 2 4 1 1) from rfl) x y [] r)
    rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add]
    have v := a [] rfl
    have t : Solves P (drawn (p+7) x (rev y []) r) k 0 f := by
      apply v.congr
      intro b e
      cases b with
      | nil => rfl
      | cons => cases e
    exact Solves.lead z (Solves.lead (shiftRoute l (restoreDraw x y [] r)) t)
  | succ d ih =>
    have z := shiftRoute l (take2 (show At sampler 0 (.take 2 4 1 1) from rfl) x y (tally (d+1)) r)
    have h := shiftAt l (show At sampler 1 (.flip 2 3) from rfl)
    let m := 3*d+(1+(2*(d+(y.length+1))+1+k))
    have t : Solves P ⟨p+1,x::y::tally d::r⟩ (1+m+1) (d+1) f := by
      apply Solves.branch h
      intro v
      exact Solves.lead (saveDraw l x y d r v)
        (ih (v::y) (fun b => f (v::b)) (fun b e => a (v::b) (congrArg Nat.succ e)))
    have j := Solves.lead z t
    rw [Nat.mul_succ,Nat.succ_add d,Nat.add_comm (3*d),Nat.add_assoc 3]
    have e : 1+(1+m+1) = 3+m := by rw [Nat.add_comm (1+m),← Nat.add_assoc,← Nat.add_assoc]
    rw [e] at j
    exact j
#print axioms Solves.congr
#print axioms sampleRun
end SatReview.Gen.Hist.VM
