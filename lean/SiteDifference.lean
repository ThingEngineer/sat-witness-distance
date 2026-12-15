import GateDifference
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {p j : Nat} {s : PairSite} {b : Box}

theorem matrixAdd (x y : Axis) (f g : Nat → Nat → Nat) :
    matrixTotal x y f + matrixTotal x y g = matrixTotal x y (fun i j => f i j + g i j) := by
  unfold matrixTotal
  rw [← addSums]
  apply sumCongr
  intro i _
  exact (addSums _ _ _).symm

def placedTotal (s : PairSite) (f : Nat → Nat) :=
  matrixTotal s.x s.y (fun i j => f (s.cell i j))

theorem siteDifference (l : LayoutOK d) (a : SiteOK d (p*j) s)
    (z : Word (owners d).length) (h : Aligned (bitsUsed s.x) b) :
    delta (placedTotal s (fun k => diag (placedCharge d z p j k) b))
      (placedTotal s (fun k => off (placedCharge d z p j k) b)) =
    mixed (matrixCount s.x s.y (siteVotes d z s)) b := by
  apply deltaRemove
  unfold placedTotal matrixCount
  rw [matrixAdd,matrixAdd,matrixAdd,matrixAdd]
  apply sumCongr
  intro u hu
  apply sumCongr
  intro v hv
  exact placedCellCross l a z h u v hu hv

theorem slotPair (d : Input) (z : Word (owners d).length) (p j v t : Nat) :
    slotScore d z p j v + slotScore d z p j t =
      sumFirst (fun k => placedCharge d z p j k v + placedCharge d z p j k t) (record d).next :=
  lossPair d z _ _

theorem slotMixed (l : LayoutOK d) (z : Word (owners d).length)
    (a : Located d p j (converted d).next (record d).next s)
    (h : Aligned (bitsUsed s.x) b) (u : InGrid p b) :
    mixed (slotScore d z p j) b = mixed (matrixCount s.x s.y (siteVotes d z s)) b := by
  let f := fun k => diag (placedCharge d z p j k) b
  let g := fun k => off (placedCharge d z p j k) b
  have r := sumAround (a:=f) (c:=g) s a.high
    (fun _ lt e => outsideCells l z a h u lt e)
  rw [(siteCol l a.ok 0).left,(siteRow l a.ok 0).left] at r
  unfold mixed
  rw [slotPair,slotPair]
  exact r.trans (siteDifference l a.ok z h)
#print axioms matrixAdd
#print axioms siteDifference
#print axioms slotPair
#print axioms slotMixed
end SatReview.Gen.Hist
