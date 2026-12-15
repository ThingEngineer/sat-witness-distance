import Preserved
namespace SatReview.Gen.Hist
open Names
variable {n : Nat}
theorem sameUnique (f : CNF n) : Unique (keepLast f) ↔ Unique f := by
  constructor
  · intro h
    cases h with
    | intro v p =>
      exact ⟨v,(sameSolutions _ _).mp p.left,fun y u => p.right y ((sameSolutions _ _).mpr u)⟩
  · intro h
    cases h with
    | intro v p =>
      exact ⟨v,(sameSolutions _ _).mpr p.left,fun y u => p.right y ((sameSolutions _ _).mp u)⟩

def classQuery (q : Input) := keepLast (formula q)

theorem classTriples (q : Input) : trueTriples (classQuery q) :=
  fun c hc => physicalTriples q c (lastSubset (formula q) c hc)

theorem classConnected (q : Input) (d : Option (Fin (owners q).length)) :
    Connected (classQuery q) d := by
  apply fromVariables (classTriples q)
  intro P z i j pi pj
  have s : shaped d P (formula q) := ⟨physicalTriples q,restoreLinks z⟩
  have a := physicalContacts q
  have e := sameOwner (owners q) (s.sub (fun c h => (onEither c _ _).mpr (Or.inr h)))
  have u := alignAll (owners q)
  have g : ∀ v, ownerKey (owners q) v ≠ 0 → grounded (ownerKey (owners q)) d P (ownerKey (owners q) v) := by
    intro v ne
    exact rowGround (tail := spares (record q).value) (rs := (record q).rows) u
      (h := fit (record q).rows (record q).value)
      (s.sub (fun c h => (onEither c _ _).mpr (Or.inl h))) (a v ne)
  exact (viaGround e g i j pi pj).mp


theorem classDegrees (q : Input) (i : Fin (owners q).length) :
    6 ≤ degree i (classQuery q) ∧ degree i (classQuery q) ≤ 7 := by
  have l := retainLast (uniqueInternal q)
    (external _ (record q).rows 0 (fit (record q).rows (record q).value))
  exact ⟨Nat.le_trans (Nat.le_of_eq (cycleFacts q i).left.symm) (l.right i),
    Nat.le_trans ((lastBound (formula q)).right i) (sixOrSeven q i).right⟩

theorem classSigns (q : Input) (i : Fin (owners q).length) (s : Bool) :
    Shows (classQuery q) i s := by
  cases physicalSigns q i s with
  | intro b h =>
    cases lastCovers _ b h.left with
    | intro c v => exact ⟨c,v.left,(v.right _).mp h.right⟩

theorem restrictedQuery (q : Input) : ClassC (classQuery q) :=
  ⟨oddWidth q,classTriples q,indexUnique (lastUnique (formula q)),classSigns q,
    fun i => ⟨Nat.le_trans (by decide : 3 ≤ 6) (classDegrees q i).left,
      (classDegrees q i).right⟩,classConnected q none,fun i => classConnected q (some i)⟩

theorem classCount (q : Input) : (classQuery q).length ≤ 3*(owners q).length :=
  Nat.le_trans (lastBound (formula q)).left (countClauses q)
#print axioms sameUnique
#print axioms classTriples
#print axioms classConnected
#print axioms classDegrees
#print axioms classSigns
#print axioms restrictedQuery
#print axioms classCount
end SatReview.Gen.Hist
