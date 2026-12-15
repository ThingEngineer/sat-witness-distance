import BilinearMoment
namespace SatReview.Gen.Hist.Walsh
open Names
def weight (w : VoteMatrix) (i j : Nat) := diff (w i j false) (w i j true)

theorem weightMass (x y : Axis) (w : VoteMatrix) :
    massZ (tensorWidth x) (tensorWidth y) (weight w) = matrixNorm x y w := by
  apply sumCongr
  intro i _
  apply sumCongr
  intro j _
  unfold energyZ weight
  rw [magDiff,deltaSwap]

theorem diffAdd (a b c d : Nat) :
    diff (a+b) (c+d) = diff a c + diff b d := (addDiff _ _ _ _).symm

theorem balanceDiff (a b : Nat) : diff (2*a) (a+b) = diff a b := by
  rw [twiceN,Nat.add_comm a b,diagDiff]

theorem centered (w : Bool → Nat) (x y : Bool) :
    diff (w false) (w true) * sign y * sign x =
    diff (2*oppositeCount w x y) (w false+w true) := by
  have e : diff (w true) (w false) = diff (2*w true) (w false+w true) := by
    rw [Nat.add_comm (w false),balanceDiff]
  have q : diff (w false) (w true) = diff (2*w false) (w false+w true) :=
    (balanceDiff _ _).symm
  cases x <;> cases y
  · rw [sign,mn,mn,mo,mo,nn]; exact q
  · rw [sign,sign,mo,mn,mo,diffNeg]; exact e
  · rw [sign,sign,mn,mo,mo,diffNeg]; exact e
  · rw [sign,mo,mo]; exact q

theorem crossProd (w x X y Y : Z) :
    (w*(y + -Y))*(x + -X) =
      (w*y*x+w*Y*X) + -(w*y*X+w*Y*x) := by
  rw [dist w y,mn,distR,dist,dist,mn (w*y),nm,nm,mn,nn,nd]
  rw [flipAdd,ac (-(w*y*X)),← flipAdd,ac (-(w*Y*x))]

theorem centerCancel (a b c d r : Nat) :
    (diff (2*a) r + diff (2*b) r) + -(diff (2*c) r + diff (2*d) r) =
      num 2*diff (a+b) (c+d) := by
  rw [addDiff,addDiff,diffNeg,addDiff,Nat.add_comm (r+r) (2*c+2*d),diagDiff,
    ← Nat.mul_add,← Nat.mul_add,← diffNum 2,mulDiff,Nat.zero_mul,Nat.zero_mul]
  rfl

theorem gateDifference (w : Bool → Nat) (x X y Y : Bool) :
    (diff (w false) (w true) * (sign y + -sign Y))*(sign x + -sign X) =
      num 2*diff (oppositeCount w x y + oppositeCount w X Y)
        (oppositeCount w X y + oppositeCount w x Y) := by
  rw [crossProd,centered,centered,centered,centered,centerCancel]
#print axioms weightMass
#print axioms diffAdd
#print axioms balanceDiff
#print axioms centered
#print axioms crossProd
#print axioms centerCancel
#print axioms gateDifference
end SatReview.Gen.Hist.Walsh
