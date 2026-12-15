import OutsideCells
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {p j : Nat} {s : PairSite}

theorem siteCol (l : LayoutOK d) (a : SiteOK d (p*j) s) (v : Nat) :
    represents (evenScore d (placeChunk p j v)) s.leftRun.value (tensorWidth s.x)
      (fun u => tensorEntry s.x u v) := by
  have b := Nat.le_trans (Nat.le_add_right (bitsUsed s.x) (bitsUsed s.y)) a.enough
  exact tensorCircuit a.bus.pos (taking a.bus.scope _) a.shapes.left
    (Nat.le_of_eq (takeLen _ _ b).symm) (takeCarries (placedCarries a.bus l v) b)
    (a.leftRows _)

theorem siteRow (l : LayoutOK d) (a : SiteOK d (p*j) s) (v : Nat) :
    represents (evenScore d (placeChunk p j v)) s.rightRun.value (tensorWidth s.y)
      (fun u => tensorEntry s.y u (v/2^bitsUsed s.x)) := by
  have b := dropEnough (k:=bitsUsed s.x) (n:=bitsUsed s.y) s.bus a.enough
  have g := (siteGrows a).left
  exact tensorCircuit (Nat.lt_of_lt_of_le a.bus.pos g)
    (raiseScope (taking (dropping a.bus.scope _) _) g) a.shapes.right
    (Nat.le_of_eq (takeLen _ _ b).symm) (takeCarries (dropCarries (placedCarries a.bus l v) _) b)
    (a.rightRows _)

def siteVotes (d : Input) (z : Word (owners d).length) (s : PairSite) : VoteMatrix :=
  fun u v => votes d z (s.cell u v)

theorem validSiteVotes (l : LayoutOK d) (a : SiteOK d (p*j) s) (z : Word (owners d).length) :
    validVotes s.x s.y (siteVotes d z s) := by
  intro u v hu hv
  have b := Nat.lt_of_lt_of_eq hu (siteCol l a 0).left.symm
  have c := Nat.lt_of_lt_of_eq hv (siteRow l a 0).left.symm
  exact (terminalWeight d z _ (siteTerminal a b c)).left

def andCost (w : Bool → Nat) (x y : Bool) := 2*w (!((!x) && (!y)))

theorem siteCost (l : LayoutOK d) (a : SiteOK d (p*j) s) (z : Word (owners d).length)
    (t u v : Nat) (hu : u < tensorWidth s.x) (hv : v < tensorWidth s.y) :
    placedCharge d z p j (s.cell u v) t =
      andCost (siteVotes d z s u v) (tensorEntry s.x u t)
        (tensorEntry s.y v (t/2^bitsUsed s.x)) := by
  have x := siteCol l a t
  have y := siteRow l a t
  have b := Nat.lt_of_lt_of_eq hu x.left.symm
  have c := Nat.lt_of_lt_of_eq hv y.left.symm
  have e := evenRoot l (placeChunk p j t)
  have g := (patchIndex b c (a.cells (placeChunk p j t))).right
  rw [rawSign e (x.right _ hu),rawSign e (y.right _ hv),e] at g
  unfold placedCharge chargeAt
  rw [outputCost _ _ (siteTerminal a b c),PairSite.cell,g]
  unfold andCost siteVotes PairSite.cell
  have m (x y : Bool) : maj x y false = (x && y) := by cases x <;> cases y <;> rfl
  rw [m]
#print axioms siteCol
#print axioms siteRow
#print axioms validSiteVotes
#print axioms siteCost
end SatReview.Gen.Hist
