import SiteDifference
namespace SatReview.Gen.Hist
open Names
-- The remaining moment hypothesis speaks only about two sign tables.
-- It contains no circuit, history, answer word or oracle.
def voteMoments (x y : Axis) :=
  let P := periodXY x y
  let boxes := rectangle P (2^bitsUsed x)
  ∀ w, validVotes x y w →
    sqTotal (matrixCount x y w) boxes (P*P) = P*P*matrixNorm x y w ∧
    totalFourth (matrixCount x y w) boxes (P*P) ≤ P*P*(9*square (matrixNorm x y w))

def roomForError (d : Input) (x y : Axis) :=
  0 < tensorWidth x * tensorWidth y ∧
  4*square (four (errorCap d + errorCap d)) ≤ tensorWidth x * tensorWidth y

variable {d : Input} {p j : Nat} {s : PairSite} {x y : Axis} {w : VoteMatrix}

theorem normAtLeast (h : validVotes x y w) : tensorWidth x*tensorWidth y ≤ matrixNorm x y w := by
  have u : matrixTotal x y (fun _ _ => 1) = tensorWidth x*tensorWidth y := by
    unfold matrixTotal
    rw [addConst,addConst,Nat.mul_one]
  rw [← u]
  apply firstMono
  intro i hi
  apply firstMono
  intro k hk
  exact squareLe (oddDelta (h _ _ hi hk)).left

theorem sitePeriod (a : s.width = p) : periodXY s.x s.y = 2^p := by
  rw [← a,PairSite.width,powerSum,Nat.mul_comm]
  rfl

theorem slotRectangle (l : LayoutOK d) (z : Word (owners d).length)
    (a : Located d p j (converted d).next (record d).next s)
    (k : Nat) (h : k < periodXY s.x s.y * periodXY s.x s.y) :
    let b := rectangle (periodXY s.x s.y) (2^bitsUsed s.x) k
    mixed (slotScore d z p j) b = mixed (matrixCount s.x s.y (siteVotes d z s)) b :=
  slotMixed l z a (alignedRectangle _ _ _)
    (boundedRectangle (2^bitsUsed s.y) (2^bitsUsed s.x) (sitePeriod a.width) (powPos _) h)

theorem slotSpread (l : LayoutOK d) (z : Word (owners d).length)
    (a : Located d p j (converted d).next (record d).next s)
    (r : roomForError d s.x s.y) (u : voteMoments s.x s.y) :
    spread (addresses (2^p)) (slotScore d z p j) (errorCap d + errorCap d) 72 := by
  let P := periodXY s.x s.y
  let boxes := rectangle P (2^bitsUsed s.x)
  let f := slotScore d z p j
  let g := matrixCount s.x s.y (siteVotes d z s)
  have h := validSiteVotes l a.ok z
  have b := normAtLeast h
  have v := u _ h
  have e : sqTotal f boxes (P*P) = sqTotal g boxes (P*P) :=
    sumCongr _ _ _ (fun k hk => congrArg square (slotRectangle l z a k hk))
  have e' : totalFourth f boxes (P*P) = totalFourth g boxes (P*P) :=
    sumCongr _ _ _ (fun k hk => congrArg square (congrArg square (slotRectangle l z a k hk)))
  have q := spreadFourth (m:=2^bitsUsed s.y) (n:=2^bitsUsed s.x) (powPos _) (powPos _)
    (Nat.lt_of_lt_of_le r.left b) (Nat.le_trans r.right b)
    (e.trans v.left) (Nat.le_trans (Nat.le_of_eq e') v.right)
  rw [← sitePeriod a.width]
  exact q
#print axioms normAtLeast
#print axioms sitePeriod
#print axioms slotRectangle
#print axioms slotSpread
end SatReview.Gen.Hist
