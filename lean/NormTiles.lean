import PhysicalMixed
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {x y : Axis} {m : Nat}

theorem firstMono (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumFirst f n ≤ sumFirst g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumFirst,sumFirst]
    exact Nat.add_le_add (ih (fun i l => h i (Nat.lt_trans l (Nat.lt_succ_self _))))
      (h _ (Nat.lt_succ_self _))

def tileNorm (d : Input) (x y : Axis) (z : Word (owners d).length) :=
  tileTotal d x y (fun u v => square (magnitudeW d z (cellId d x y u v)))

theorem constTiles (d : Input) (x y : Axis) (n : Nat) :
    tileTotal d x y (fun _ _ => n) =
      ((firstAxis d x).value.length*(secondAxis d x y).value.length)*n := by
  unfold tileTotal
  rw [addConst,addConst,Rank.reassoc]

theorem boundTiles {f g : Nat → Nat → Nat}
    (h : ∀ u v, u < (firstAxis d x).value.length → v < (secondAxis d x y).value.length →
      f u v ≤ g u v) : tileTotal d x y f ≤ tileTotal d x y g := by
  apply firstMono
  intro u hu
  apply firstMono
  exact fun v hv => h u v hu hv

theorem normRange (o : LayoutOK d) (e : d.axes = [(x,y)]) (z : Word (owners d).length) :
    let n := (firstAxis d x).value.length*(secondAxis d x y).value.length
    n ≤ tileNorm d x y z ∧ tileNorm d x y z ≤ n*169 := by
  have low : tileTotal d x y (fun _ _ => 1) ≤ tileNorm d x y z := by
    apply boundTiles
    intro u v hu hv
    exact squareLe (terminalWeight d z _ (cellTerminal o e hu hv)).right.left
  have high : tileNorm d x y z ≤ tileTotal d x y (fun _ _ => 169) := by
    apply boundTiles
    intro u v hu hv
    exact squareLe (terminalWeight d z _ (cellTerminal o e hu hv)).right.right.left
  rw [constTiles,Nat.mul_one] at low
  rw [constTiles] at high
  exact ⟨low,high⟩

theorem normSquare (o : LayoutOK d) (e : d.axes = [(x,y)]) (z : Word (owners d).length)
    (a : (firstAxis d x).value.length = m) (c : (secondAxis d x y).value.length = m) :
    square m ≤ tileNorm d x y z := by
  have h := (normRange o e z).left
  rw [a,c] at h
  exact h

#print axioms firstMono
#print axioms constTiles
#print axioms boundTiles
#print axioms normRange
#print axioms normSquare
end SatReview.Gen.Hist
