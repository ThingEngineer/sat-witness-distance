import StartAccept
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
theorem allowed (d : Input) (h : d.limit ≤ 2^d.n) (j : Nat) :
    (∃ a, valid a (tested d) ∧ readRank a d.extra = j) ↔ j < d.limit := by
  have fit := Nat.lt_of_le_of_lt h (roomForInitial d)
  constructor
  · intro x
    cases x with
    | intro a y =>
      have p := (testMeaning d a).mp y.left
      rw [← y.right]
      exact (belowLimit d a fit p.left p.right.left).mp p.right.right
  · intro l
    cases (coreDet d).existsFor (Hist.seed d.extra j) with
    | intro a u =>
      have k := inputReady d
      have p := keepPins k.right.left u.left (seedPins d.extra j)
      have e : readRank a d.extra = j := (stableWord k.right.right.left u.left).trans
        (seedRank d.extra j (Nat.lt_of_lt_of_le l h))
      have m := ((coreParts d a).mp u.right).left
      exact ⟨a,(testMeaning d a).mpr ⟨p,m,
        (belowLimit d a fit p m).mpr (by rw [e]; exact l)⟩,e⟩

theorem determined (d : Input) (a b : Env) (u : valid a (tested d))
    (v : valid b (tested d)) (same : readRank a d.extra = readRank b d.extra) :
    preserve a b (lengthID d.extra) := by
  have p := (testMeaning d a).mp u
  have q := (testMeaning d b).mp v
  have k := inputReady d
  have c := plusDet (available k.left true) k.right.left d.w k.right.right.right
    (numberScope k.right.left d.w d.limit) true
  rw [← (comparatorNames d).left]
  exact c.unique a b p.right.left q.right.left (prefixRank p.left q.left same)
#print axioms allowed
#print axioms determined
end SatReview.Gen.Hist.VM.Start
