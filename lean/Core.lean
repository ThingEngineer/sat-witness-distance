import RankInput
namespace SatReview.Gen.Hist
open Names
def beginAt (d : Input) := (allocate d.extra 1).next
def cmp (d : Input) :=
  let p := constants d.extra
  plus p d.w (extended d.extra) (number p d.w d.limit) true (beginAt d)
def restoreAll (d : Input) :=
  history (constants d.extra) d.w d.r d.maps (extended d.extra) (cmp d).next
def checkAll (d : Input) :=
  checkSource (constants d.extra) (restoreAll d).value d.source (restoreAll d).next

-- Strip only the input incidences and the four pin tests, which allocate no names.
def core (d : Input) :=
  let p := constants d.extra
  let x := extended d.extra
  seqB (plus p d.w x (number p d.w d.limit) true) fun comparison =>
  seqB (history p d.w d.r d.maps x) fun ys =>
  seqB (checkSource p ys d.source) fun z => done (comparison.snd,ys,z)

theorem coreNext (d : Input) : (core d (beginAt d)).next = cutoff d := rfl
theorem coreParts (d : Input) (a : Env) :
    valid a (core d (beginAt d)).rows ↔
    valid a (cmp d).rows ∧ valid a (restoreAll d).rows ∧ valid a (checkAll d).rows := by
  have f := joinValid a (checkAll d).rows []
  have e : valid a ((checkAll d).rows ++ []) ↔ valid a (checkAll d).rows :=
    ⟨fun h => (f.mp h).left,fun h => f.mpr ⟨h,True.intro⟩⟩
  unfold core
  apply peel
  apply peel
  exact e

theorem pinFalse (a : Env) (x : Wire) (i : Nat) :
    valid a (force (neg x) i).rows ↔ readW a x = false := by
  apply Iff.trans (pinTruth a (neg x) i)
  rw [readNeg]
  cases readW a x
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨(fun h => by cases h),(fun h => by cases h)⟩

theorem frontParts (d : Input) (a : Env) :
    valid a (front d 1).rows ↔
    Pins (constants d.extra) a ∧ valid a (core d (beginAt d)).rows ∧
      readW a (cmp d).value.snd = false ∧ readW a (checkAll d).value = true := by
  let p := constants d.extra
  let ix := beginAt d
  let c := cmp d
  let k := checkAll d
  have f : valid a (front d 1).rows ↔ valid a (allocate d.extra 1).rows ∧
      valid a (force (neg p.zero) ix).rows ∧ valid a (force p.one ix).rows ∧
      valid a c.rows ∧ valid a (force (neg c.value.snd) c.next).rows ∧
      valid a (restoreAll d).rows ∧ valid a k.rows ∧ valid a (force k.value k.next).rows ∧ True := by
    unfold front
    apply peel
    apply peel
    apply peel
    apply peel
    apply peel
    apply peel
    apply peel
    apply validSeq
  apply Iff.trans f
  have zero := pinFalse a p.zero ix
  have one := pinTruth a p.one ix
  have test := pinFalse a c.value.snd c.next
  have accept := pinTruth a k.value k.next
  constructor
  · intro h
    have g := h.right.right.right
    have z := g.right.right
    exact ⟨⟨zero.mp h.right.left,one.mp h.right.right.left⟩,
      (coreParts d a).mpr ⟨g.left,z.left,z.right.left⟩,test.mp g.right.left,accept.mp z.right.right.left⟩
  · intro h
    have g := (coreParts d a).mp h.right.left
    exact ⟨allocationValid d.extra a,zero.mpr h.left.left,one.mpr h.left.right,g.left,
      test.mpr h.right.right.left,g.right.left,g.right.right,accept.mpr h.right.right.right,True.intro⟩

theorem inputReady (d : Input) : 0 < beginAt d ∧
    InScope allNames (beginAt d) (constants d.extra) ∧
    InScope allNames (beginAt d) (rankBus d.extra) ∧
    InScope allNames (beginAt d) (extended d.extra) := by
  have r := allocateRun (available (Nat.zero_lt_succ 0) true) d.extra
  have p : InScope allNames (beginAt d) (constants d.extra) := r.out.left
  have q : InScope allNames (beginAt d) (rankBus d.extra) := r.out.right
  exact ⟨r.grows,p,q,app q (ys:=[(constants d.extra).zero,(constants d.extra).zero])
    ⟨p.left,p.left,True.intro⟩⟩

theorem coreDet (d : Input) : Det allNames (beginAt d) (core d) := by
  have a := inputReady d
  have h := available a.left true
  have hp := a.right.left
  have hx := a.right.right.right
  unfold core
  apply bindDet (plusDet h hp d.w hx (numberScope hp d.w d.limit) true)
  intro j ij c hc
  apply bindDet (historyDet (Nat.lt_of_lt_of_le a.left ij)
    (raiseScope hp ij) (raiseScope hx ij) d.w d.r d.maps)
  intro k jk ys hy
  have ik := Nat.le_trans ij jk
  apply bindDet (checkDet (h.up ik) (raiseScope hp ik) hy d.source)
  intro l kl z hz
  exact pureDet ⟨raiseScope (x:=c.snd) hc.right (Nat.le_trans jk kl),raiseScope hy kl,hz⟩

theorem cmpPos (d : Input) : 0 < (cmp d).next := by
  have a := inputReady d
  have h := plusRun (available a.left true) a.right.left d.w a.right.right.right
    (numberScope a.right.left d.w d.limit) true
  exact Nat.lt_of_lt_of_le a.left h.grows

theorem roomForInitial (d : Input) : 2^d.n < 2^d.w := by
  have e : 2^d.n < 2^(d.n+1) := by
    rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_one]
    exact Nat.add_lt_add_left (powPos _) _
  exact Nat.lt_of_lt_of_le e (powMono (Nat.le_succ _))
#print axioms coreNext
#print axioms coreParts
#print axioms pinFalse
#print axioms frontParts
#print axioms inputReady
#print axioms coreDet
#print axioms cmpPos
#print axioms roomForInitial
end SatReview.Gen.Hist
