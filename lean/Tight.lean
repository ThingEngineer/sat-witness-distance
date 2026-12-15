import Isolate
namespace SatReview.Gen.Hist
open Names
def Tight (k x y : Nat) := x ≤ y ∧ (k = 0 → x = y)

theorem tightAdd {k x y u v : Nat} (h : Tight k x y) (g : Tight k u v) :
    Tight k (x+u) (y+v) := by
  refine ⟨Nat.add_le_add h.left g.left,?_⟩
  intro e
  rw [h.right e,g.right e]

theorem tightSum {k : Nat} (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → Tight k (f i) (g i)) :
    Tight k (sumFirst f n) (sumFirst g n) :=
  ⟨firstMono _ _ _ (fun i l => (h i l).left),
    fun e => sumCongr _ _ _ (fun i l => (h i l).right e)⟩

theorem tightRemove {k a x y : Nat} (h : Tight k (a+x) (a+y)) : Tight k x y :=
  ⟨plusCancel h.left,fun e => Rank.cancelEq (h.right e)⟩

theorem tightScale {k x y : Nat} (w : Nat) (h : Tight k x y) : Tight k (w*x) (w*y) :=
  ⟨Nat.mul_le_mul_left _ h.left,fun e => congrArg (fun a => w*a) (h.right e)⟩

theorem tightAverage {α : Type} (μ : CountSpace α) {k : Nat} (f g : α → Nat)
    (h : ∀ a, Tight k (f a) (g a)) : Tight k (μ.total f) (μ.total g) :=
  ⟨μ.mono _ _ (fun a => (h a).left),fun e => totalEq _ _ _ (fun a => (h a).right e)⟩

theorem tightPair {α : Type} (μ : CountSpace α) {k : Nat} (f g : α → Nat)
    {u : α → α} (p : permutes μ u)
    (h : ∀ a, Tight k (f a+f (u a)) (g a+g (u a))) :
    Tight k (μ.total f) (μ.total g) := by
  have q := tightAverage μ _ _ h
  rw [μ.add,μ.add,p f,p g,← twiceN,← twiceN] at q
  exact ⟨Nat.le_of_mul_le_mul_left q.left (by decide),fun e =>
    Nat.le_antisymm (Nat.le_of_mul_le_mul_left q.left (by decide))
      (Nat.le_of_mul_le_mul_left (Nat.le_of_eq (q.right e).symm) (by decide))⟩

theorem tightSlope (a c b R k : Nat) :
    let x := delta (a+b) c
    let y := delta a (c+b)
    let X := square x+R
    let Y := square y+R
    Tight k ((a+b)*X^k + (c+b)*Y^k)
      (c*X^k + a*Y^k + b*(billPower k x X + billPower k y Y)) := by
  intro x y X Y
  refine ⟨pairedSlope a c b R k,?_⟩
  intro e
  rw [e,Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,Nat.mul_one,Nat.mul_one]
  have h (v s : Nat) : billPower 0 v s = 1 := by
    unfold billPower surcharge
    rw [Nat.pow_zero,Nat.mul_zero,Nat.zero_mul]
  rw [h,h,Nat.mul_add,Nat.mul_one,swapPair,Nat.add_comm a c]

#print axioms tightAdd
#print axioms tightSum
#print axioms tightRemove
#print axioms tightScale
#print axioms tightAverage
#print axioms tightPair
#print axioms tightSlope
end SatReview.Gen.Hist
