/- Standalone Lean 4.0.0 pilot. No imports beyond Init.
   This file bounds the stated inventory. It does not prove that a machine
   emits the inventory or prove the complexity-class implications. -/
namespace SatReview

def bit (b : Bool) : Nat := if b then 1 else 0
def xor2 (x y : Bool) := (x && !y) || (!x && y)
def sumBit (x y c : Bool) := xor2 (xor2 x y) c
def carry (x y c : Bool) := (x && y) || ((xor2 x y) && c)
def mux (q x y : Bool) := (q && x) || (!q && y)
def maj (x y z : Bool) := (x && y) || (x && z) || (y && z)

theorem fullAdder (x y c : Bool) :
    bit (sumBit x y c) + 2 * bit (carry x y c) = bit x + bit y + bit c := by
  cases x <;> cases y <;> cases c <;> rfl

theorem selectBit (q x y : Bool) : mux q x y = (if q then x else y) := by
  cases q <;> cases x <;> cases y <;> rfl

-- True represents the sign +1. For three factors the sign product is parity.
theorem relativeProduct (x y r : Bool) :
    maj (maj x y (!r)) (maj x (!y) r) (maj (!x) y r) =
      xor2 (xor2 x y) r := by
  cases x <;> cases y <;> cases r <;> rfl

-- No axiom fixes one witness across calls. Coverage of survivors is a hypothesis.
theorem survives {Old New : Type} (good keep : Old → Prop) (lift : New → Old)
    (cover : ∀ i, keep i → ∃ j, lift j = i)
    (preserve : (∃ i, good i) → ∃ i, good i ∧ keep i) :
    (∃ j, good (lift j)) ↔ (∃ i, good i) := by
  constructor
  · intro h
    cases h with
    | intro j hj => exact ⟨lift j, hj⟩
  · intro h
    cases preserve h with
    | intro i hi =>
      cases cover i hi.right with
      | intro j ej =>
        exact ⟨j, ej.symm ▸ hi.left⟩

-- W is the word width, m the clause count, H the number of maps.
def gates (W m H : Nat) :=
  5*W + 3*m + 8*(H*(W*W)) + 13*(H*W)
def ordinary (n W m H r : Nat) :=
  28*gates W m H + 32 + 20*(H*r) + 8*(r-1) + 4*(n+1)
def deviation (H r : Nat) :=
  4 * (H * ((16 + 8*r) * (r + 1 + 2*(r*r))))

-- Direct proofs keep even the arithmetic lemmas within the empty allowlist.
private theorem addMul (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem mulAssoc (a b c : Nat) : (a*b)*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

private theorem times {x B : Nat} (k : Nat) (hx : x ≤ B) :
    k*x ≤ k*B := Nat.mul_le_mul_left k hx

private theorem combine {x y a b B : Nat}
    (hx : x ≤ a*B) (hy : y ≤ b*B) : x+y ≤ (a+b)*B := by
  rw [addMul]
  exact Nat.add_le_add hx hy

private theorem unitBound {x B : Nat} (h : x ≤ B) : x ≤ 1*B := by
  rw [Nat.one_mul]
  exact h

private theorem raise {B : Nat} (k : Nat) (h : 1 ≤ B) : k ≤ k*B := by
  have a := times k h
  rw [Nat.mul_one] at a
  exact a

private theorem scale {x a B : Nat} (k : Nat) (h : x ≤ a*B) : k*x ≤ (k*a)*B := by
  rw [mulAssoc]
  exact times k h

private theorem prod {x y a b S T : Nat} (h : x ≤ a*S) (g : y ≤ b*T) :
    x*y ≤ (a*b)*(S*T) := by
  have p := Nat.mul_le_mul h g
  rw [← mulAssoc, mulAssoc a S b, Nat.mul_comm S b,
      ← mulAssoc a b S, mulAssoc (a*b) S T] at p
  exact p

theorem ordinaryBound (n W m H r S : Nat)
    (hn : n+1 ≤ S) (hw : W ≤ S) (hm : m ≤ S) (hr : r ≤ S)
    (hs : 1 ≤ S) :
    ordinary n W m H r ≤ 876*((H+1)*(S*S)) := by
  let B := (H+1)*(S*S)
  have hu : 1 ≤ H+1 := Nat.succ_le_succ (Nat.zero_le H)
  have hH : H ≤ H+1 := Nat.le_add_right H 1
  have ss : S ≤ S*S := raise S hs
  have sb : S ≤ B := Nat.le_trans ss (by
    have h := Nat.mul_le_mul_right (S*S) hu
    rw [Nat.one_mul] at h
    exact h)
  have gw : H*(W*W) ≤ B := Nat.mul_le_mul hH (Nat.mul_le_mul hw hw)
  have gw' : H*W ≤ B := Nat.mul_le_mul hH (Nat.le_trans hw ss)
  have gr : H*r ≤ B := Nat.mul_le_mul hH (Nat.le_trans hr ss)
  have g : gates W m H ≤ 29*B :=
    combine (combine (combine (times 5 (Nat.le_trans hw sb))
      (times 3 (Nat.le_trans hm sb))) (times 8 gw)) (times 13 gw')
  have raw : r-1 ≤ B := Nat.le_trans (Nat.sub_le r 1) (Nat.le_trans hr sb)
  exact combine (combine (combine (combine (scale 28 g)
      (raise 32 (Nat.le_trans hs sb))) (times 20 gr)) (times 8 raw))
      (times 4 (Nat.le_trans hn sb))

theorem deviationBound (H r S : Nat) (hr : r ≤ S) (hs : 1 ≤ S) :
    deviation H r ≤ 384 * ((H+1)*(S*(S*S))) := by
  have ss : S ≤ S*S := raise S hs
  have a : 16+8*r ≤ 24*S := combine (raise 16 hs) (times 8 hr)
  have b : r+1+2*(r*r) ≤ 4*(S*S) :=
    combine (combine (unitBound (Nat.le_trans hr ss))
      (unitBound (Nat.le_trans hs ss))) (times 2 (Nat.mul_le_mul hr hr))
  exact scale 4 (prod (unitBound (Nat.le_add_right H 1)) (prod a b))

theorem errorBudget (n W m H r S : Nat)
    (hn : n+1 ≤ S) (hw : W ≤ S) (hm : m ≤ S) (hr : r ≤ S) (hs : 1 ≤ S) :
    ordinary n W m H r + deviation H r ≤ 1260*((H+1)*(S*(S*S))) := by
  have c := Nat.mul_le_mul_right (S*S) hs
  rw [Nat.one_mul] at c
  exact combine (Nat.le_trans (ordinaryBound n W m H r S hn hw hm hr hs)
      (times 876 (Nat.mul_le_mul_left (H+1) c))) (deviationBound H r S hr hs)

#print axioms fullAdder
#print axioms selectBit
#print axioms relativeProduct
#print axioms survives
#print axioms ordinaryBound
#print axioms deviationBound
#print axioms errorBudget

-- A bounded verifier cannot have a unique global function as witness.
-- Prefix uniqueness must be used instead. No external library is imported.
def ReadsOnly (N : Nat) (sat : (Nat → Bool) → Prop) : Prop :=
  ∀ a b, (∀ i, i < N → a i = b i) → sat a → sat b

theorem tailAmbiguity (N : Nat) (sat : (Nat → Bool) → Prop)
    (bound : ReadsOnly N sat) (a : Nat → Bool) (ha : sat a) :
    ∃ b, sat b ∧ b N ≠ a N := by
  let b : Nat → Bool := fun i => if i < N then a i else !(a i)
  have eq : ∀ i, i < N → a i = b i := by
    intro i hi
    exact (if_pos hi).symm
  have ne : b N ≠ a N := by
    have e : b N = !(a N) := if_neg (Nat.lt_irrefl N)
    rw [e]
    cases a N <;> intro h <;> cases h
  exact ⟨b, bound a b eq ha, ne⟩

def restrict (N : Nat) (a : Nat → Bool) : Fin N → Bool := fun i => a i.val

def extend (N : Nat) (w : Fin N → Bool) : Nat → Bool :=
  fun i => if h : i < N then w ⟨i,h⟩ else false

-- Pointwise uniqueness on the first N bits, without function extensionality.
theorem uniquePrefix (N : Nat) (sat : (Nat → Bool) → Prop)
    (bound : ReadsOnly N sat) :
    (∃ a, sat a ∧ ∀ b, sat b → ∀ i, i < N → a i = b i) ↔
    (∃ w, sat (extend N w) ∧ ∀ v, sat (extend N v) → ∀ i, w i = v i) := by
  have res : ∀ a i, i < N → a i = extend N (restrict N a) i := by
    intro a i hi
    unfold extend
    rw [dif_pos hi]
    rfl
  have ext : ∀ w (i : Fin N), extend N w i.val = w i := by
    intro w i
    unfold extend
    rw [dif_pos i.isLt]
  constructor
  · intro h
    cases h with
    | intro a ha =>
      refine ⟨restrict N a, bound a _ (res a) ha.left, ?_⟩
      intro v hv i
      exact Eq.trans (ha.right _ hv i.val i.isLt) (ext v i)
  · intro h
    cases h with
    | intro w hw =>
      refine ⟨extend N w, hw.left, ?_⟩
      intro b hb i hi
      exact Eq.trans (ext w ⟨i, hi⟩) (hw.right (restrict N b) (bound b _ (res b) hb) ⟨i, hi⟩)

#print axioms tailAmbiguity
#print axioms uniquePrefix

end SatReview

