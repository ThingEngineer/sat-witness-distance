import DeltaLaw
namespace SatReview.Gen.Hist
open Names
def amplitude (K : Nat) (f : Nat → Nat) (s : Nat) := delta (2*f s) K
def HalfMass (K P : Nat) (f : Nat → Nat) := 2*sumFirst f P = P*K
structure Centered (K P n : Nat) (f : Nat → Nat) : Prop where
  total : HalfMass K P f
  horizontal : ∀ s, s < P → HalfMass K P (fun t => f (mix n s t))
  vertical : ∀ s, s < P → HalfMass K P (fun t => f (mix n t s))

variable {K P n : Nat} {f : Nat → Nat}

theorem meanLine (h : Centered K P n f) (s : Nat) (l : s < P) :
    P * amplitude K f s ≤
    2 * sumFirst (fun t => mixed f ⟨s,mix n s t,mix n t s,t⟩) P := by
  let a := fun t => f s + f t
  let b := fun t => f (mix n s t) + f (mix n t s)
  have top : 2*sumFirst a P = P*(2*f s) + P*K := by
    rw [addSums (fun _ => f s) f P,addConst,Nat.mul_add,rotateProduct]
    exact congrArg (fun u => P*(2*f s) + u) h.total
  have base : 2*sumFirst b P = P*K+P*K := by
    rw [addSums (fun t => f (mix n s t)) (fun t => f (mix n t s)) P,Nat.mul_add]
    have u : 2*sumFirst (fun t => f (mix n s t)) P = P*K := h.horizontal s l
    have v : 2*sumFirst (fun t => f (mix n t s)) P = P*K := h.vertical s l
    rw [u,v]
  have e := Nat.mul_le_mul_left 2 (deltaSum a b P)
  rw [← deltaScale,top,base,deltaShift,deltaScale] at e
  exact e

theorem meanLower (pos : 0 < P) (h : Centered K P n f) :
    P * sumFirst (amplitude K f) P ≤ 2 * absTotal f (rectangle P n) (P*P) := by
  let g := fun s t => mixed f ⟨s,mix n s t,mix n t s,t⟩
  have e : absTotal f (rectangle P n) (P*P) =
      sumFirst (fun i => sumFirst (g i) P) P := quotientSum g P P pos
  rw [e,← scaleSum,← scaleSum]
  exact firstMono _ _ _ (meanLine h)

#print axioms meanLine
#print axioms meanLower
end SatReview.Gen.Hist
