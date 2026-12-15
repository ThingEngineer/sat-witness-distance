import ResidueList
namespace SatReview.Gen.Hist
open Names
abbrev Keep := (d : Input) → Word (owners d).length → Nat → Bool
def selected (f : Keep) (d : Input) (z : Word (owners d).length) :=
  gather (f d z) 0 (2^d.r)

def selectRule (f : Keep) : Rule := fun d z =>
  let kept := selected f d z
  let period := 2^d.r
  let q := d.limit/period
  (⟨q,kept⟩,kept.length*q + d.limit%period)

variable {d : Input} {z : Word (owners d).length} {f : Keep} {B : Nat}
theorem selectedTable (nonempty : 0 < (selected f d z).length) :
    Table d.r (selectRule f d z).fst := by
  have h := gatherShape (f d z) 0 (2^d.r)
  rw [Nat.zero_add] at h
  exact ⟨nonempty,h.left,fun i hi => (h.right.bound i hi).right,h.right.order⟩

theorem selectedStep (nonempty : 0 < (selected f d z).length) :
    Step d.r (selectRule f d z).fst (selectRule f d z).snd d.limit := by
  refine ⟨selectedTable nonempty,d.limit%2^d.r,Nat.mod_lt _ (powPos _),rfl,?_⟩
  exact (qrDecomp d.limit (2^d.r)).symm.trans (Nat.add_comm _ _)

theorem omittedFalse {t : Nat} (lt : t < 2^d.r)
    (no : omitted (selectRule f d z).fst t) : f d z t = false := by
  cases e : f d z t with
  | false => rfl
  | true =>
    have h : t < 0+2^d.r := by rw [Nat.zero_add]; exact lt
    exact False.elim (no (gatherKeeps (f d z) 0 _ t (Nat.zero_le t) h e))

theorem selectedPace (ask : threshold d ≤ d.limit)
    (nonempty : 0 < (selected f d z).length)
    (rate : 2^d.r ≤ B * (2^d.r - (selected f d z).length)) :
    Pace B d.r (selectRule f d z).fst (selectRule f d z).snd d.limit :=
  ⟨selectedStep nonempty,ask,rate⟩

def massBound (B : Nat) (f : Keep) (d : Input) (z : Word (owners d).length) :=
  0 < (selected f d z).length ∧ 2^d.r ≤ B * (2^d.r - (selected f d z).length)

def margins (f : Keep) (d : Input) (z : Word (owners d).length) (slack : Nat) :=
  ∀ t, t < 2^d.r → f d z t = false →
    ∃ L, predicts d z t L ∧ (owners d).length + slack + errorCap d < L

theorem fromMargins {slack : Nat} (m : margins f d z slack) :
    justified d z (selectRule f d z).fst slack :=
  fun t lt no => m t lt (omittedFalse lt no)

#print axioms selectedTable
#print axioms selectedStep
#print axioms omittedFalse
#print axioms selectedPace
#print axioms fromMargins
end SatReview.Gen.Hist
