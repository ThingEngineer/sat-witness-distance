import AxisEntries
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {x y : Axis} {t j m n : Nat}

def centeredHead : Axis → Prop
  | [] => False
  | b::_ => ∀ i, i < blockWidth b → fair (2^b.width) (blockEntry b i)

theorem fairRange {f : Nat → Bool}
    (h : ∀ i, i < m → fair n (fun j => f (i*n+j))) :
    fair (m*n) f := by
  unfold fair
  rw [gridSum,← scaleSum]
  have e := sumCongr (fun i => 2*sumFirst (fun j => bit (f (i*n+j))) n)
    (fun _ => n) m (fun i hi => h i hi)
  exact e.trans (addConst n m)

theorem fairComp {f g : Nat → Bool} (h : fair n f) (e : ∀ i, i < n → g i = f i) :
    fair n g := by
  have u := sumCongr (fun i => bit (g i)) (fun i => bit (f i)) n
    (fun i l => congrArg bit (e i l))
  unfold fair
  rw [u]
  exact h

theorem fairOutput {f : Nat → Bool} (h : fair n f) (g : Bool → Bool)
    (e : bit (g true)+bit (g false) = 1) : fair n (fun j => g (f j)) := by
  have a := fairRead h (fun b => bit (g b))
  unfold HalfMass at a
  rw [e,Nat.mul_one] at a
  exact a

theorem tensorFair (h : centeredHead x) (l : j < tensorWidth x) :
    fair (2^bitsUsed x) (tensorEntry x j) := by
  cases x with
  | nil => exact False.elim h
  | cons b bs =>
    rw [tensorWidth] at l
    have c := h _ (productIndex l).left
    rw [usedCons,powJoin,Nat.mul_comm]
    apply fairRange
    intro i _
    let q := tensorEntry bs (j%tensorWidth bs) i
    have a := fairOutput c (fun v => v == q) (by cases q <;> rfl)
    apply fairComp a
    intro r hr
    have u := qrAt (i:=i) (x:=i*2^b.width+r) (powPos b.width) hr (by rw [Nat.mul_comm])
    rw [tensorEntry,← u.left]
    unfold blockEntry
    rw [← u.right,Nat.mod_eq_of_lt hr]

theorem fairQuotient {f : Nat → Bool} (hn : 0 < n) (h : fair m f) :
    fair (m*n) (fun i => f (i/n)) := by
  have e := quotientSum (fun i _ => bit (f i)) m n hn
  have q := sumCongr (fun i => sumFirst (fun _ => bit (f i)) n)
    (fun i => n*bit (f i)) m (fun i _ => addConst _ _)
  have r := e.trans (q.trans (scaleSum (fun i => bit (f i)) n m))
  unfold fair at *
  dsimp only at r
  rw [r,rotateProduct,h,Nat.mul_comm]

theorem fairAxesOfHeads (o : LayoutOK d) (e : d.axes = [(x,y)])
    (hx : centeredHead x) (hy : centeredHead y) :
    FairAxes d x y (2^bitsUsed y * 2^bitsUsed x) := by
  constructor
  · intro u hu
    rw [(colRep o e 0).left] at hu
    have f := fairOutput (tensorFair hx hu) (fun v => !v) rfl
    apply fairRange
    intro i _
    apply fairComp f
    intro j _
    have s : lowSame (bitsUsed x) (i*2^bitsUsed x+j) j := by
      rw [Nat.mul_comm]
      exact lowDigit _ _ _
    exact ((firstMatch o e s).right u).trans (colEntry o e hu j)
  · intro v hv
    rw [(rowRep o e 0).left] at hv
    exact fairComp (fairQuotient (powPos _) (fairOutput (tensorFair hy hv)
      (fun u => !u) rfl)) (fun i _ => rowEntry o e hv i)

#print axioms fairRange
#print axioms fairComp
#print axioms fairOutput
#print axioms tensorFair
#print axioms fairQuotient
#print axioms fairAxesOfHeads
end SatReview.Gen.Hist
