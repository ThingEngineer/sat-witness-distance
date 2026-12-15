import AxisSplit
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {x y : Axis} {p s t : Nat}

theorem firstMatch (o : LayoutOK d) (e : d.axes = [(x,y)])
    (same : ∀ j, j < bitsUsed x → digit s j = digit t j) :
    matchesAxis (evenScore d s) (evenScore d t) (converted d).next
      ((addressBus d).take (bitsUsed x)) x := by
  have h := pairSpace o e
  have u := Nat.le_trans (Nat.le_add_right _ _) h.right
  have w := busMatch o s t 0 (bitsUsed x) (by rw [Nat.zero_add]; exact u)
    (fun j l => by rw [Nat.zero_add]; exact same j l)
  have g : bitsUsed x ≤ (addressBus d).length := by rw [busSize]; exact u
  exact isolatedAxis (busPos d) ((evenRoot o s).trans (evenRoot o t).symm) w h.left.left
    (Nat.le_of_eq (takeLen _ _ g).symm)
    ((scoreSplit e).right.right _ (evalValid o.axis _).right).fst
    ((scoreSplit e).right.right _ (evalValid o.axis _).right).fst

theorem secondMatch (o : LayoutOK d) (e : d.axes = [(x,y)])
    (same : ∀ j, digit s (bitsUsed x+j) = digit t (bitsUsed x+j)) :
    matchesAxis (evenScore d s) (evenScore d t) (firstAxis d x).next
      (((addressBus d).drop (bitsUsed x)).take (bitsUsed y)) y := by
  have h := pairSpace o e
  have u := firstGrows d x
  have w := busMatch o s t _ _ h.right (fun j _ => same j)
  have g : bitsUsed x+bitsUsed y ≤ (addressBus d).length := by rw [busSize]; exact h.right
  exact isolatedAxis (Nat.lt_of_lt_of_le (busPos d) u)
    ((evenRoot o s).trans (evenRoot o t).symm) (raiseScope w u) h.left.right
    (Nat.le_of_eq (takeLen _ _ (dropEnough _ g)).symm)
    ((scoreSplit e).right.right _ (evalValid o.axis _).right).snd
    ((scoreSplit e).right.right _ (evalValid o.axis _).right).snd

def lowSame (p s t : Nat) := ∀ j, j < p → digit s j = digit t j
def highSame (p s t : Nat) := ∀ j, digit s (p+j) = digit t (p+j)

structure Aligned (p : Nat) (b : Box) : Prop where
  west : lowSame p b.ul b.ll
  east : lowSame p b.ur b.lr
  north : highSame p b.ul b.ur
  south : highSame p b.ll b.lr

theorem mixBits (p a b : Nat) :
    lowSame p (mix (2^p) a b) b ∧ highSame p a (mix (2^p) a b) := by
  unfold mix
  rw [Nat.mul_comm]
  constructor
  · intro j lt
    rw [lowDigit _ _ _ _ lt,modDigit _ _ _ lt]
  · intro j
    have e := highDigit p (a/2^p) (a%2^p) j (Nat.mod_lt _ (powPos p))
    rw [asGrid] at e
    rw [e,highDigit _ _ _ _ (Nat.mod_lt _ (powPos p))]

theorem alignedRectangle (p P j : Nat) : Aligned p (rectangle P (2^p) j) := by
  have a := mixBits p (j/P) (j%P)
  have b := mixBits p (j%P) (j/P)
  exact ⟨fun i h => (b.left i h).symm,a.left,a.right,fun i => (b.right i).symm⟩

#print axioms firstMatch
#print axioms secondMatch
#print axioms mixBits
#print axioms alignedRectangle
end SatReview.Gen.Hist
