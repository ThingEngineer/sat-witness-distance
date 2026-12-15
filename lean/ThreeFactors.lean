import MaskBalance
namespace SatReview.Gen.Hist.Walsh
open Names
def padded (X : SignTable) : Nat → Nat → Z
  | 0,_ => num 1
  | j+1,t => col X j t

variable {X : SignTable} {n i m : Nat} {f : Nat → Z}

theorem plainZero (h : total f n = num 0) : neutral X n i 0 f := by
  intro ps l _
  cases ps with
  | nil => exact (totalCong _ _ _ (fun t _ => mo (f t))).trans h
  | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ l)

theorem peel (h : ∀ j, j ≤ i → neutral X n i m (fun t => f t * padded X j t)) :
    neutral X n i (m+1) f := by
  apply maskExtension
  · intro ps l e
    have u := h 0 (Nat.zero_le _) ps l e
    exact (totalCong _ _ n (fun t _ => congrArg (fun z => z*num (mask X t ps))
      (mo (f t)).symm)).trans u
  · exact fun j hj => h (j+1) hj

theorem threeFactors (h : ∀ a b c, a ≤ i → b ≤ i → c ≤ i →
    total (fun t => f t * (padded X a t * (padded X b t * padded X c t))) n = num 0) :
    neutral X n i 3 f := by
  apply peel
  intro a ha
  apply peel
  intro b hb
  apply peel
  intro c hc
  apply plainZero
  refine (totalCong _ _ n ?_).trans (h a b c ha hb hc)
  intro t _
  dsimp only
  rw [ma,ma]

def labelOf (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => v i

def triple (k : Nat) (v : Nat → Nat) (a b c : Nat) :=
  joinCode k (labelOf v a) (joinCode k (labelOf v b) (labelOf v c))

def avoidsTriple (k i : Nat) (v : Nat → Nat) (r : Nat) :=
  ∀ a b c, a ≤ i → b ≤ i → c ≤ i → r ≠ triple k v a b c

def codeTable (k : Nat) (v : Nat → Nat) : SignTable := fun i t => character k (v i) t

theorem paddedChi (k : Nat) (v : Nat → Nat) (a t : Nat) :
    padded (codeTable k v) a t = chi k (labelOf v a) t := by
  cases a with
  | zero => exact (chiZero k t).symm
  | succ a => rfl

theorem independentCodes {k d : Nat} {v : Nat → Nat}
    (h : ∀ i, i < d → v i < 2^k ∧ avoidsTriple k i v (v i)) :
    fourWise (2^k) d (codeTable k v) := by
  intro j l
  apply fromNeutral
  apply threeFactors
  intro a b c ha hb hc
  have z := uncorrelated (h j l).left (joinBound _ _ _) ((h j l).right a b c ha hb hc)
  refine (totalCong _ _ _ ?_).trans z
  intro t _
  dsimp only
  rw [paddedChi,paddedChi,paddedChi,chiProduct,chiProduct]
  rfl
#print axioms plainZero
#print axioms peel
#print axioms threeFactors
#print axioms paddedChi
#print axioms independentCodes
end SatReview.Gen.Hist.Walsh
