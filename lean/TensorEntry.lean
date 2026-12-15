import AddressDigits
namespace SatReview.Gen.Hist
open Names
variable {a : Env} {i t : Nat} {xs ys : Signals} {b : Block}

def blockWidth (b : Block) := (b.rows.getD 0 []).length
def blockEntry (b : Block) (j t : Nat) :=
  (b.rows.getD (t%2^b.width) []).getD j false

def tensorWidth : Axis → Nat
  | [] => 1
  | b::bs => blockWidth b * tensorWidth bs

def tensorEntry : Axis → Nat → Nat → Bool
  | [], _, _ => true
  | b::bs, j, t => blockEntry b (j/tensorWidth bs) t ==
      tensorEntry bs (j%tensorWidth bs) (t/2^b.width)

def represents (a : Env) (xs : Signals) (n : Nat) (f : Nat → Bool) :=
  xs.length = n ∧ ∀ j, j < n → active a (xs.getD j root) = f j

theorem blockRep (pos : 0 < i) (scope : InScope allNames i xs) (size : b.rows.length = 2^b.width)
    (le : b.width ≤ xs.length) (h : carries a xs t)
    (ok : valid a (fixedTable (xs.take b.width) b i).rows) :
    represents a (fixedTable (xs.take b.width) b i).value (blockWidth b)
      (fun j => blockEntry b j t) := by
  have fit : rowOK b (xs.take b.width) := by
    unfold rowOK
    rw [takeLen _ _ le,size]
  have w := fixedValue pos (taking scope b.width) fit a ok
  have e : (fixedTable (xs.take b.width) b i).value.length = blockWidth b :=
    (freshBooleans i (b.rows.getD 0 [])).len
  refine ⟨e,?_⟩
  intro j hj
  have u := w j (Nat.lt_of_lt_of_eq hj e.symm)
  unfold chosen at u
  rw [carriesAddress (takeCarries h le),takeLen _ _ le] at u
  exact u

theorem pairRep {m n : Nat} {f g : Nat → Bool} (hx : represents a xs m f)
    (hy : represents a ys n g) (ok : valid a (pairsOf timesRel xs ys i).rows) :
    represents a (pairsOf timesRel xs ys i).value (m*n)
      (fun j => f (j/n) == g (j%n)) := by
  have u := productPatch xs ys i
  have w := u.left
  rw [hx.left,hy.left] at w
  refine ⟨w,?_⟩
  intro j lt
  have q := productIndex lt
  have e := u.right a ok (j/n) (j%n) (Nat.lt_of_lt_of_eq q.left hx.left.symm)
    (Nat.lt_of_lt_of_eq q.right.left hy.left.symm)
  rw [hy.left,q.right.right,hx.right _ q.left,hy.right _ q.right.left] at e
  exact e

#print axioms blockRep
#print axioms pairRep
end SatReview.Gen.Hist
