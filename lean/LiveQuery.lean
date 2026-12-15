import VoteKeep
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {g : CNF d.n}

theorem uniqueQuery (l : Legal d g) (o : LayoutOK d) (u : Unique g)
    (h : Has (formula d)) : Unique (formula d) := by
  cases h with
  | intro v hv =>
    cases u with
    | intro x a =>
      refine ⟨v,hv,?_⟩
      intro w hw
      apply rankUnique o.axis v w hv hw
      apply liftInj l.maps
      rw [← (decodedSound l v hv).right,← (decodedSound l w hw).right,restoredCode l w hw]
      apply sameCode _ _ _ (restoredBound l v hv)
      intro i
      exact (restoredBits l v hv i).symm.trans
        ((a.right _ (finiteSound l v hv).left i).symm.trans (a.right _ (finiteSound l w hw).left i))

def queryTape (m : Program) (d : Input) := fuel m (restrictedPacket d)
def randomOutput (m : Program) (d : Input) (b : Bits) :=
  output m (restrictedPacket d) b (owners d).length

def marks (d : Input) (z : Word (owners d).length) (t : Nat) :=
  decide ((owners d).length + errorCap d < cachedLoss d z t)

def coinMarks (m : Program) (d : Input) (t : Nat) (b : Bits) :=
  marks d (randomOutput m d b) t

def residueOf (d : Input) (v : Word (owners d).length) := rankOf d v % 2^d.r

theorem successSafe (o : LayoutOK d) (v : Word (owners d).length)
    (sat : Sat (formula d) v) (one : ∀ w, Sat (formula d) w → ∀ i, v i = w i)
    (z : Word (owners d).length) (ok : Close Half (classQuery d) z) :
    marks d z (residueOf d v) = false := by
  cases explainsHalf d z ((sameClose _ _ _).mp ok) with
  | intro w h =>
    have near := h.right
    have eq : ham z w = ham z v := by
      unfold ham
      apply distanceLocal
      intro i hi
      rw [extend,extend,dif_pos hi,dif_pos hi,one w h.left]
    rw [eq] at near
    apply decide_eq_false
    intro p
    exact Nat.not_le_of_gt (residueSafe o v sat (cachedCorrect o z _) (slack := 0) p) near

def uniqueCorrect (m : Program) (p : Chance) :=
  ∀ n g, uniqueOn restricted3 n g → Has g → AtLeast p.num p.den (fuel m (putCNF g []))
    (fun b => Close Half g (output m (putCNF g []) b n))

theorem liveCall (l : Legal d g) (o : LayoutOK d) (u : Unique g)
    (h : Has (formula d)) {m : Program} {p : Chance} (ok : uniqueCorrect m p) :
    ∃ v, Sat (formula d) v ∧
      AtLeast p.num p.den (queryTape m d)
        (fun b => Close Half (classQuery d) (randomOutput m d b)) ∧
      ∀ b, Close Half (classQuery d) (randomOutput m d b) →
        coinMarks m d (residueOf d v) b = false := by
  have a := uniqueQuery l o u h
  have r := ok _ _ ⟨restrictedQuery d,(sameUnique _).mpr a⟩ ((sameHas _).mpr h)
  cases a with
  | intro v e => exact ⟨v,e.left,r,fun b => successSafe o v e.left e.right _⟩
#print axioms uniqueQuery
#print axioms successSafe
#print axioms liveCall
end SatReview.Gen.Hist
