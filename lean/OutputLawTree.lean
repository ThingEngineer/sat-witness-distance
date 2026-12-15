import OutputLawFlip
namespace SatReview.Gen.Hist.VM.OutputLaw
open Names Iso Aff
inductive Tree (P : Listing) : Config → Nat → Nat → Response → Prop where
  | done {t : Nat} {y : Bits} {r : Bank} {f : Response}
      (e : ∀ b : Bits, b.length = t → f b = y) : Tree P ⟨P.length,y::r⟩ 0 t f
  | lead {s u : Config} {n k t : Nat} {f : Response} :
      Route P s n u → Tree P u k t f → Tree P s (n+k) t f
  | branch {p z o k t : Nat} {xs : Bank} {f : Response}
      (h : At P p (.flip z o))
      (a : ∀ v : Bool, Tree P ⟨if v then o else z,xs⟩ k t (fun b => f (v::b))) :
      Tree P ⟨p,xs⟩ (k+1) (t+1) f
  | weaken {s : Config} {n k t : Nat} {f : Response} :
      Tree P s n t f → n ≤ k → Tree P s k t f

def extra (D : Nat) := ejectTime D D+1
theorem last {P : Listing} {t D : Nat} {y : Bits} {r : Bank} {f : Response}
    (k : Nat) (l : distance (y::r) ≤ D) (e : ∀ b : Bits, b.length = t → f b = y) :
    OutputLaw.Law (Aff.returned k P) (physical k P ⟨P.length,y::r⟩) (extra D) t f := by
  have a := storage y r
  have u := Nat.le_trans a.left l
  have v := Nat.le_trans a.right l
  have q := OutputLaw.stop (s:=⟨address k P P.length+8,y,[]⟩)
    (ejectLoaded k P 8 (.stop true) rfl) e
  have p := ejectPath (ejectLoaded k P) y (VM.pack r)
  exact grow (lead p q) (Nat.succ_le_succ (Nat.add_le_add
    (Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 3 u)) (Nat.succ_le_succ v))
    (Nat.succ_le_succ (Nat.mul_le_mul_left 2 u))))
#print axioms last
end SatReview.Gen.Hist.VM.OutputLaw
