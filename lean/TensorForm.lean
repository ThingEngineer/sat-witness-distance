import TensorFair
namespace SatReview.Gen.Hist
open Names
abbrev VoteMatrix := Nat → Nat → Bool → Nat

def validVotes (x y : Axis) (w : VoteMatrix) :=
  ∀ i j, i < tensorWidth x → j < tensorWidth y → w i j true + w i j false = 13

def matrixTotal (x y : Axis) (f : Nat → Nat → Nat) :=
  sumFirst (fun i => sumFirst (f i) (tensorWidth y)) (tensorWidth x)

def matrixNorm (x y : Axis) (w : VoteMatrix) :=
  matrixTotal x y (fun i j => square (delta (w i j true) (w i j false)))

def matrixCount (x y : Axis) (w : VoteMatrix) (t : Nat) :=
  matrixTotal x y (fun i j => oppositeCount (w i j)
    (tensorEntry x i t) (tensorEntry y j (t/2^bitsUsed x)))

def matrixMass (x y : Axis) := tensorWidth x*tensorWidth y*13
def periodXY (x y : Axis) := 2^bitsUsed y * 2^bitsUsed x
def tensorEstimates (D : Nat) (x y : Axis) :=
  ∀ w, validVotes x y w →
    SignEstimates D (matrixNorm x y w) (matrixMass x y) (periodXY x y) (matrixCount x y w)

def answerMatrix (d : Input) (x y : Axis) (z : Word (owners d).length) : VoteMatrix :=
  fun i j => votes d z (cellId d x y i j)

variable {d : Input} {x y : Axis}
theorem answerValid (o : LayoutOK d) (e : d.axes = [(x,y)]) (z : Word (owners d).length) :
    validVotes x y (answerMatrix d x y z) := by
  intro i j hi hj
  have a := Nat.lt_of_lt_of_eq hi (colRep o e 0).left.symm
  have b := Nat.lt_of_lt_of_eq hj (rowRep o e 0).left.symm
  exact (terminalWeight d z _ (cellTerminal o e a b)).left

theorem matrixTransfer (o : LayoutOK d) (e : d.axes = [(x,y)]) (z : Word (owners d).length) :
    tileNorm d x y z = matrixNorm x y (answerMatrix d x y z) ∧
    totalMass d x y = matrixMass x y ∧
    ∀ t, negative d x y z t = matrixCount x y (answerMatrix d x y z) t := by
  have a := (colRep o e 0).left
  have b := (rowRep o e 0).left
  refine ⟨?_,?_,?_⟩
  · unfold tileNorm tileTotal
    rw [a,b]
    rfl
  · unfold totalMass
    rw [a,b]
    rfl
  · intro t
    unfold negative tileTotal
    rw [a,b]
    apply sumCongr
    intro i hi
    apply sumCongr
    intro j hj
    have q (w : Bool → Nat) (u v : Bool) :
        oppositeCount w (!u) (!v) = oppositeCount w u v := by
      cases u <;> cases v <;> rfl
    unfold negCell
    rw [colEntry o e hi,rowEntry o e hj,q]
    rfl

theorem tensorToSigns {D : Nat} (o : LayoutOK d) (e : d.axes = [(x,y)])
    (s : tensorEstimates D x y) : HasEstimates d x y (2^bitsUsed y) D := by
  intro z
  have u := matrixTransfer o e z
  have w := s _ (answerValid o e z)
  rw [u.left,u.right.left]
  constructor
  · have h := w.first
    have q : sumFirst (amplitude (matrixMass x y) (negative d x y z)) (periodXY x y) =
        sumFirst (amplitude (matrixMass x y) (matrixCount x y (answerMatrix d x y z))) (periodXY x y) := by
      apply sumCongr
      intro i _
      unfold amplitude
      rw [u.right.right]
    rw [← q] at h
    exact h
  · have h := w.second
    have q : sumFirst (energy (matrixMass x y) (negative d x y z)) (periodXY x y) =
        sumFirst (energy (matrixMass x y) (matrixCount x y (answerMatrix d x y z))) (periodXY x y) := by
      apply sumCongr
      intro i _
      unfold energy amplitude
      rw [u.right.right]
    rw [← q] at h
    exact h

#print axioms answerValid
#print axioms matrixTransfer
#print axioms tensorToSigns
end SatReview.Gen.Hist
