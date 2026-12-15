import Visible
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {g : CNF d.n}

def rankOf (d : Input) (v : Word (owners d).length) := readRank (decode d v) d.extra
def original (d : Input) (v : Word (owners d).length) :=
  unsigned (decode d v) (restoreAll d).value

theorem recordParts (d : Input) (a : Env) :
    valid a (record d).rows ↔ valid a (front d 1).rows ∧ valid a (back d).rows := by
  rw [(recordSplit d).left]
  exact joinValid _ _ _

theorem rankScope (d : Input) :
    InScope allNames (cutoff d) (rankBus d.extra) ∧ 0 < cutoff d := by
  have h := (coreDet d).run.grows
  rw [coreNext] at h
  have u := inputReady d
  exact ⟨raiseScope u.right.right.left h,Nat.lt_of_lt_of_le u.left h⟩

theorem logicalComplete (l : Legal d g) (axis : AxisData d.r d.axes)
    (j : Nat) (hj : good d g j) : ∃ a, valid a (record d).rows ∧ readRank a d.extra = j := by
  cases frontExists l j hj with
  | intro a ha =>
    have r := rankScope d
    cases (scoreDet r.right r.left axis).existsFor a with
    | intro b hb =>
      cases globalLayout d with
      | intro u hu =>
        have ok := stableRows hu.pre hb.left ha.left
        exact ⟨b,(recordParts d b).mpr ⟨ok,hb.right⟩,(stableWord r.left hb.left).trans ha.right⟩

theorem logicalUnique (axis : AxisData d.r d.axes) (a b : Env)
    (ha : valid a (record d).rows) (hb : valid b (record d).rows)
    (eq : readRank a d.extra = readRank b d.extra) : preserve a b (record d).next := by
  have p := (recordParts d a).mp ha
  have q := (recordParts d b).mp hb
  have r := rankScope d
  rw [(recordSplit d).right.left]
  exact (scoreDet r.right r.left axis).unique a b p.right q.right
    (frontUnique d p.left q.left eq)

theorem decodedSound (l : Legal d g) (v : Word (owners d).length) (sat : Sat (formula d) v) :
    good d g (rankOf d v) ∧ original d v = rebuild d.r d.maps (rankOf d v) := by
  have f := ((recordParts d _).mp (decodeValid d v sat)).left
  have q := (frontIff l _).mp f
  exact ⟨q.right.right,(restored l q.left q.right.right.left
    ((coreParts d _).mp q.right.left).right.left).right⟩

theorem goodLift (l : Legal d g) (axis : AxisData d.r d.axes) (j : Nat)
    (h : good d g j) : ∃ v, Sat (formula d) v ∧ rankOf d v = j := by
  cases logicalComplete l axis j h with
  | intro a ha =>
    have ok := (encodeIff d a).mpr ha.left
    exact ⟨encoded d a,ok,(rankVisible d _ a (roundTrip d _ ok)).trans ha.right⟩

theorem rankUnique (axis : AxisData d.r d.axes) (v w : Word (owners d).length)
    (hv : Sat (formula d) v) (hw : Sat (formula d) w) (eq : rankOf d v = rankOf d w) :
    ∀ i, v i = w i := by
  have e := logicalUnique axis _ _ (decodeValid d v hv) (decodeValid d w hw) eq
  intro i
  exact (roundTrip d v hv i).symm.trans
    ((e _ (ownerRange d i)).symm.trans (roundTrip d w hw i))

theorem rankBijection (l : Legal d g) (axis : AxisData d.r d.axes) (j : Nat) :
    good d g j ↔ ∃ v, Sat (formula d) v ∧ rankOf d v = j ∧
      ∀ w, Sat (formula d) w → rankOf d w = j → ∀ i, v i = w i := by
  constructor
  · intro h
    cases goodLift l axis j h with
    | intro v e =>
      exact ⟨v,e.left,e.right,fun w hw f => rankUnique axis v w e.left hw (e.right.trans f.symm)⟩
  · intro h
    cases h with
    | intro v e =>
      rw [← e.right.left]
      exact (decodedSound l v e.left).left

theorem survivorBijection (l : Legal d g) (axis : AxisData d.r d.axes) (x : Nat) :
    (survivor d.r d.maps (2^d.n) x ∧ Accept g (asBit x)) ↔
    ∃ v, Sat (formula d) v ∧ original d v = x ∧
      ∀ w, Sat (formula d) w → original d w = x → ∀ i, v i = w i := by
  constructor
  · intro h
    cases (survivorIff l.maps x).mp h.left with
    | intro j hj =>
      have p : good d g j := ⟨hj.left,by rw [hj.right]; exact h.right⟩
      cases goodLift l axis j p with
      | intro v hv =>
        have f := (decodedSound l v hv.left).right
        rw [hv.right,hj.right] at f
        refine ⟨v,hv.left,f,?_⟩
        intro w hw eq
        have u := (decodedSound l w hw).right.symm.trans eq
        exact rankUnique axis v w hv.left hw (hv.right.trans (liftInj l.maps (hj.right.trans u.symm)))
  · intro h
    cases h with
    | intro v e =>
      have t := decodedSound l v e.left
      have eq := t.right.symm.trans e.right.left
      exact ⟨(survivorIff l.maps x).mpr ⟨_,t.left.left,eq⟩,by rw [← eq]; exact t.left.right⟩

theorem hasGood (l : Legal d g) (axis : AxisData d.r d.axes) :
    Has (formula d) ↔ ∃ j, good d g j := by
  constructor
  · intro h
    cases h with
    | intro v hv => exact ⟨_,(decodedSound l v hv).left⟩
  · intro h
    cases h with
    | intro j hj =>
      cases goodLift l axis j hj with
      | intro v hv => exact ⟨v,hv.left⟩
#print axioms recordParts
#print axioms rankScope
#print axioms logicalComplete
#print axioms logicalUnique
#print axioms decodedSound
#print axioms goodLift
#print axioms rankUnique
#print axioms rankBijection
#print axioms survivorBijection
#print axioms hasGood
end SatReview.Gen.Hist
