import GreedyCount
namespace SatReview.Gen.Hist.Walsh
open Names
-- Store the completed prefix newest first. Its earlier positions keep their indices.
def readCodes : List Nat → Nat → Nat
  | [],_ => 0
  | r::rs,j => if j = rs.length then r else readCodes rs j

def buildCodes (k : Nat) : Nat → List Nat
  | 0 => []
  | i+1 =>
    let rs := buildCodes k i
    freeIndex (blocked k i (readCodes rs)) (2^k) :: rs

theorem builtSize (k i : Nat) : (buildCodes k i).length = i := by
  induction i with
  | zero => rfl
  | succ i h => exact congrArg Nat.succ h

def codes (k d : Nat) := readCodes (buildCodes k d)

theorem codesStep (k i j : Nat) : codes k (i+1) j =
    if j = i then freeIndex (blocked k i (codes k i)) (2^k) else codes k i j := by
  unfold codes
  rw [buildCodes]
  dsimp only
  rw [readCodes,builtSize]

theorem labelsAgree {v w : Nat → Nat} {i : Nat}
    (e : ∀ j, j < i → v j = w j) (a : Nat) (l : a ≤ i) :
    labelOf v a = labelOf w a := by
  cases a with
  | zero => rfl
  | succ j => exact e j l

theorem reuse {k i r : Nat} {v w : Nat → Nat} (a : avoidsTriple k i v r)
    (e : ∀ j, j < i → v j = w j) : avoidsTriple k i w r := by
  intro l m n x y z
  have u := a l m n x y z
  unfold triple at *
  rw [labelsAgree e l x,labelsAgree e m y,labelsAgree e n z] at u
  exact u

theorem triplesMono {a b : Nat} (l : a ≤ b) : triples a ≤ triples b :=
  Nat.mul_le_mul l (Nat.mul_le_mul l l)

theorem codesSafe {k d : Nat} (p : triples d < 2^k) :
    ∀ j, j < d → codes k d j < 2^k ∧ avoidsTriple k j (codes k d) (codes k d j) := by
  induction d with
  | zero => exact fun _ l => False.elim (Nat.not_lt_zero _ l)
  | succ d ih =>
    have u := ih (Nat.lt_of_le_of_lt (triplesMono (Nat.le_succ _)) p)
    have e (j : Nat) (l : j < d) : codes k d j = codes k (d+1) j := by
      rw [codesStep,if_neg (Nat.ne_of_lt l)]
    intro j h
    cases Nat.lt_or_ge j d with
    | inl l =>
      rw [← e _ l]
      exact ⟨(u _ l).left,reuse (u _ l).right (fun i r => e _ (Nat.lt_trans r l))⟩
    | inr l =>
      rw [Nat.le_antisymm (Nat.le_of_lt_succ h) l]
      have v : codes k (d+1) d = freeIndex (blocked k d (codes k d)) (2^k) := by
        rw [codesStep,if_pos rfl]
      have t := freeFound (Nat.lt_of_le_of_lt (Nat.le_of_eq (blockedMass k d (codes k d))) p)
      rw [v]
      exact ⟨t.left,reuse (unblocked t.right) e⟩

def table (k d : Nat) :=
  let rs := buildCodes k d
  tabulate (codeTable k (readCodes rs)) d k

theorem independentTable {k d : Nat} (p : triples d < 2^k) :
    fourWise (2^k) d (codeTable k (codes k d)) :=
  independentCodes (codesSafe p)
#print axioms builtSize
#print axioms codesStep
#print axioms labelsAgree
#print axioms reuse
#print axioms triplesMono
#print axioms codesSafe
#print axioms independentTable
end SatReview.Gen.Hist.Walsh
