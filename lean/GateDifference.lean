import SiteEntries
namespace SatReview.Gen.Hist
open Names
theorem crossRemove {a b c d u v : Nat} (e : a+u = b+v) (f : c+u = d+v) :
    a+d = b+c := by
  apply Rank.cancelEq (a:=u)
  rw [← Nat.add_assoc,Nat.add_comm u a,e,Nat.add_assoc,
      Nat.add_left_comm u b c,Nat.add_comm u c,f,Nat.add_comm v d]

theorem deltaRemove {a b c d : Nat} (e : a+d = b+c) : delta a b = delta c d := by
  rw [← deltaShift a b d,e,Nat.add_comm b c,Nat.add_comm b d,deltaShift]

theorem andDifference (w : Bool → Nat) (x X y Y : Bool) :
    (andCost w x y + andCost w X Y) + (oppositeCount w X y + oppositeCount w x Y) =
    (andCost w X y + andCost w x Y) + (oppositeCount w x y + oppositeCount w X Y) := by
  have t := crossRemove (crossGate w (!x) (!X) (!y) (!Y)) (crossSigns w (!x) (!X) (!y) (!Y))
  have q (a b : Bool) : oppositeCount w (!a) (!b) = oppositeCount w a b := by
    cases a <;> cases b <;> rfl
  rw [q,q,q,q] at t
  exact t

def voteEntry (x y : Axis) (w : VoteMatrix) (u v t : Nat) :=
  oppositeCount (w u v) (tensorEntry x u t) (tensorEntry y v (t/2^bitsUsed x))

variable {d : Input} {p j : Nat} {s : PairSite} {b : Box}

theorem placedCellCross (l : LayoutOK d) (a : SiteOK d (p*j) s)
    (z : Word (owners d).length) (h : Aligned (bitsUsed s.x) b)
    (u v : Nat) (hu : u < tensorWidth s.x) (hv : v < tensorWidth s.y) :
    let f := placedCharge d z p j (s.cell u v)
    let g := voteEntry s.x s.y (siteVotes d z s) u v
    diag f b + off g b = off f b + diag g b := by
  have t (r k : Nat) (e : highSame (bitsUsed s.x) r k) :
      tensorEntry s.y v (r/2^bitsUsed s.x) = tensorEntry s.y v (k/2^bitsUsed s.x) := by
    apply tensorDigits
    intro i _
    rw [← tailDigits,← tailDigits,e]
  dsimp only
  unfold diag off voteEntry
  have q := fun t => siteCost l a z t u v hu hv
  rw [q,q,q,q,← tensorDigits _ u _ _ h.west,← tensorDigits _ u _ _ h.east,
    ← t _ _ h.north,← t _ _ h.south]
  exact andDifference _ _ _ _ _
#print axioms crossRemove
#print axioms deltaRemove
#print axioms andDifference
#print axioms placedCellCross
end SatReview.Gen.Hist
