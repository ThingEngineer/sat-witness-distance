import Core
namespace SatReview.Gen.Hist
open Names
structure Legal (d : Input) (g : CNF d.n) : Prop where
  src : d.source = unpack g
  width : Width g
  room : d.r < d.w
  maps : Chain d.r d.maps d.limit (2^d.n)

def good (d : Input) (g : CNF d.n) (j : Nat) :=
  j < d.limit ∧ Accept g (asBit (rebuild d.r d.maps j))

variable {d : Input} {g : CNF d.n} {a b : Env}

theorem compareAccept (l : Legal d g) (pins : Pins (constants d.extra) a)
    (ok : valid a (cmp d).rows) :
    readW a (cmp d).value.snd = false ↔ readRank a d.extra < d.limit := by
  have f := Nat.lt_of_le_of_lt (chainBound l.maps) (roomForInitial d)
  have t : readW a (cmp d).value.snd = true ↔ d.limit ≤ unsigned a (extended d.extra) :=
    (compareNumber (i:=beginAt d) pins (extendedSize d.extra) f ok).left
  rw [extendedValue _ _ pins] at t
  constructor
  · intro e
    cases Nat.lt_or_ge (readRank a d.extra) d.limit with
    | inl h => exact h
    | inr h => cases e.symm.trans (t.mpr h)
  · intro h
    cases e : readW a (cmp d).value.snd with
    | false => rfl
    | true => exact False.elim (Nat.not_le_of_gt h (t.mp e))

theorem restored (l : Legal d g) (pins : Pins (constants d.extra) a)
    (lt : readRank a d.extra < d.limit)
    (ok : valid a (restoreAll d).rows) :
    (restoreAll d).value.length = d.w ∧
    unsigned a (restoreAll d).value = rebuild d.r d.maps (readRank a d.extra) := by
  have e := extendedValue _ _ pins
  have t := historyValue l.maps (cmpPos d) pins l.room (roomForInitial d)
    (extendedSize d.extra) (by rw [e];exact lt) ok
  rw [e] at t
  exact t

theorem sourceAccept (l : Legal d g) (pins : Pins (constants d.extra) a)
    (lt : readRank a d.extra < d.limit)
    (u : valid a (restoreAll d).rows) (v : valid a (checkAll d).rows) :
    readW a (checkAll d).value = true ↔ Accept g (asBit (rebuild d.r d.maps (readRank a d.extra))) := by
  have r := restored l pins lt u
  have len : d.n ≤ (restoreAll d).value.length := by
    rw [r.left]
    exact Nat.le_add_right _ _
  have e (src : Source) (he : src = unpack g)
      (h : valid a (checkSource (constants d.extra) (restoreAll d).value src (restoreAll d).next).rows) :
      readW a (checkSource (constants d.extra) (restoreAll d).value src (restoreAll d).next).value =
        eval (asBit (rebuild d.r d.maps (readRank a d.extra))) g := by
    cases he
    have eq := checkValue g l.width len pins _ h
    rw [r.right] at eq
    exact eq
  have eq : readW a (checkAll d).value = eval (asBit (rebuild d.r d.maps (readRank a d.extra))) g :=
    e d.source l.src v
  exact ⟨fun h => eq.symm.trans h,fun h => eq.trans h⟩

theorem frontIff (l : Legal d g) (a : Env) :
    valid a (front d 1).rows ↔ Pins (constants d.extra) a ∧
      valid a (core d (beginAt d)).rows ∧ good d g (readRank a d.extra) := by
  apply Iff.trans (frontParts d a)
  constructor
  · intro h
    have c := (coreParts d a).mp h.right.left
    have t := (compareAccept l h.left c.left).mp h.right.right.left
    exact ⟨h.left,h.right.left,t,(sourceAccept l h.left t c.right.left c.right.right).mp h.right.right.right⟩
  · intro h
    have c := (coreParts d a).mp h.right.left
    have t := h.right.right.left
    exact ⟨h.left,h.right.left,(compareAccept l h.left c.left).mpr t,
      (sourceAccept l h.left t c.right.left c.right.right).mpr h.right.right.right⟩

theorem frontExists (l : Legal d g) (j : Nat) (h : good d g j) :
    ∃ a, valid a (front d 1).rows ∧ readRank a d.extra = j := by
  cases (coreDet d).existsFor (seed d.extra j) with
  | intro a ha =>
    have init := inputReady d
    have p := keepPins init.right.left ha.left (seedPins d.extra j)
    have e : readRank a d.extra = j :=
      (stableWord init.right.right.left ha.left).trans
        (seedRank d.extra j (Nat.lt_of_lt_of_le h.left (chainBound l.maps)))
    exact ⟨a,(frontIff l a).mpr ⟨p,ha.right,by rw [e];exact h⟩,e⟩

theorem frontUnique (d : Input) (u : valid a (front d 1).rows)
    (v : valid b (front d 1).rows) (e : readRank a d.extra = readRank b d.extra) :
    preserve a b (cutoff d) := by
  have p := (frontParts d a).mp u
  have q := (frontParts d b).mp v
  exact (coreDet d).unique a b p.right.left q.right.left (prefixRank p.left q.left e)

theorem exactFront (l : Legal d g) (v : Nat) :
    (survivor d.r d.maps (2^d.n) v ∧ Accept g (asBit v)) ↔
    ∃ a, valid a (front d 1).rows ∧ unsigned a (restoreAll d).value = v := by
  constructor
  · intro h
    cases (survivorIff l.maps v).mp h.left with
    | intro j hj =>
      have p : good d g j := ⟨hj.left,by rw [hj.right];exact h.right⟩
      cases frontExists l j p with
      | intro a ha =>
        have t := (frontIff l a).mp ha.left
        have eq := (restored l t.left t.right.right.left
          ((coreParts d a).mp t.right.left).right.left).right
        rw [ha.right,hj.right] at eq
        exact ⟨a,ha.left,eq⟩
  · intro h
    cases h with
    | intro a ha =>
      have t := (frontIff l a).mp ha.left
      have eq := (restored l t.left t.right.right.left
        ((coreParts d a).mp t.right.left).right.left).right.symm.trans ha.right
      exact ⟨(survivorIff l.maps v).mpr ⟨_,t.right.right.left,eq⟩,
        by rw [← eq]; exact t.right.right.right⟩
#print axioms compareAccept
#print axioms restored
#print axioms sourceAccept
#print axioms frontIff
#print axioms frontExists
#print axioms frontUnique
#print axioms exactFront
end SatReview.Gen.Hist
