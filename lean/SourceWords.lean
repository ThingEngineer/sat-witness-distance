import Bijection
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {g : CNF d.n}
def code (d : Input) (w : Word d.n) := readRank (extend _ w) d.extra
def restoredWord (d : Input) (v : Word (owners d).length) : Word d.n :=
  fun i => readW (decode d v) ((restoreAll d).value.getD i.val (constants d.extra).zero)

theorem codeBit (d : Input) (w : Word d.n) (i : Fin d.n) :
    digit (code d w) i.val = w i := by
  have e := (rankDigits (extend _ w) d.extra i.val i.isLt).symm
  have q : extend _ w i.val = w i := by unfold extend; rw [dif_pos i.isLt]
  exact e.trans q

theorem codeSat (d : Input) (g : CNF d.n) (w : Word d.n) :
    Sat g w ↔ Accept g (asBit (code d w)) := by
  have t (i : Nat) (hi : i < d.n) : extend _ w i = asBit (code d w) i := by
    unfold extend
    rw [dif_pos hi]
    exact (codeBit d w ⟨i,hi⟩).symm
  exact ⟨onlyDeclared g _ _ t,onlyDeclared g _ _ (fun i hi => (t i hi).symm)⟩

theorem sameCode (d : Input) (x : Nat) (w : Word d.n) (lt : x < 2^d.n)
    (h : ∀ i : Fin d.n, digit x i.val = w i) : x = code d w := by
  apply digitsInject x _ d.n
  · intro j hj
    exact (h ⟨j,hj⟩).trans (codeBit d w ⟨j,hj⟩).symm
  · rw [shiftSmall _ _ lt,shiftSmall d.n (code d w) (rankBound _ _)]

theorem restoredBits (l : Legal d g) (v : Word (owners d).length) (sat : Sat (formula d) v)
    (i : Fin d.n) : restoredWord d v i = digit (original d v) i.val := by
  have h := ((recordParts d _).mp (decodeValid d v sat)).left
  have t := (frontIff l _).mp h
  have len := (restored l t.left t.right.right.left
    ((coreParts d _).mp t.right.left).right.left).left
  have e : i.val < (restoreAll d).value.length := by
    rw [len]
    exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  exact digitsAt _ _ _ _ e

theorem restoredBound (l : Legal d g) (v : Word (owners d).length) (h : Sat (formula d) v) :
    original d v < 2^d.n := by
  have e := decodedSound l v h
  rw [e.right]
  exact liftBound l.maps e.left.left

theorem restoredCode (l : Legal d g) (v : Word (owners d).length) (h : Sat (formula d) v) :
    original d v = code d (restoredWord d v) :=
  sameCode d _ _ (restoredBound l v h) (fun i => (restoredBits l v h i).symm)

theorem finiteSound (l : Legal d g) (v : Word (owners d).length) (h : Sat (formula d) v) :
    Sat g (restoredWord d v) ∧
    atRank d.r d.maps (2^d.n) (rankOf d v) (code d (restoredWord d v)) := by
  have t := decodedSound l v h
  have e := t.right.symm.trans (restoredCode l v h)
  exact ⟨(codeSat d g _).mpr (by rw [← e];exact t.left.right),
    (atRankIff l.maps _ _).mpr ⟨t.left.left,e⟩⟩

theorem wordBijection (l : Legal d g) (axis : AxisData d.r d.axes) (w : Word d.n) :
    (Sat g w ∧ survivor d.r d.maps (2^d.n) (code d w)) ↔
    ∃ v, Sat (formula d) v ∧ (∀ i, restoredWord d v i = w i) ∧
      ∀ u, Sat (formula d) u → (∀ i, restoredWord d u i = w i) → ∀ i, v i = u i := by
  have eq (u : Word (owners d).length) (hu : Sat (formula d) u)
      (ew : ∀ i, restoredWord d u i = w i) : original d u = code d w :=
    sameCode d _ _ (restoredBound l u hu) (fun i => (restoredBits l u hu i).symm.trans (ew i))
  constructor
  · intro h
    cases (survivorBijection l axis (code d w)).mp ⟨h.right,(codeSat d g w).mp h.left⟩ with
    | intro v hv =>
      refine ⟨v,hv.left,?_,fun u hu e => hv.right.right u hu (eq u hu e)⟩
      intro i
      rw [restoredBits l v hv.left,hv.right.left,codeBit]
  · intro h
    cases h with
    | intro v hv =>
      have t := decodedSound l v hv.left
      have e := t.right.symm.trans (eq v hv.left hv.right.left)
      exact ⟨(codeSat d g w).mpr (by rw [← e]; exact t.left.right),
        (survivorIff l.maps _).mpr ⟨_,t.left.left,e⟩⟩

theorem initialQuery (l : Legal d g) (axis : AxisData d.r d.axes) (empty : d.maps = []) :
    Has (formula d) ↔ Has g := by
  constructor
  · intro h
    cases h with
    | intro v hv => exact ⟨_,(finiteSound l v hv).left⟩
  · intro h
    cases h with
    | intro w hw =>
      have s : survivor d.r d.maps (2^d.n) (code d w) := by
        rw [empty]
        exact ⟨_,rankBound (extend _ w) d.extra,rfl⟩
      cases (wordBijection l axis w).mp ⟨hw,s⟩ with
      | intro v hv => exact ⟨_,hv.left⟩
#print axioms codeBit
#print axioms codeSat
#print axioms sameCode
#print axioms restoredBits
#print axioms restoredBound
#print axioms restoredCode
#print axioms finiteSound
#print axioms wordBijection
#print axioms initialQuery
end SatReview.Gen.Hist
