import SiteMoments
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {p L : Nat} {q : Chance}

structure PackedSchedule (q : Chance) (d : Input) (p L : Nat) : Prop where
  packing : PackedPairs d p
  count : d.axes.length = square L
  positive : 0 < L
  size : markScale q*(72*2)*8 ≤ L
  moments : ∀ x y, (x,y) ∈ d.axes → voteMoments x y
  room : ∀ t, shrinking q d t → threshold d ≤ t.snd →
    ∀ x y, (x,y) ∈ d.axes → roomForError (atStage d t) x y

theorem packedCertificate (a : PackedSchedule q d p L)
    {t : HistoryState} (h : shrinking q d t) (b : threshold d ≤ t.snd)
    (z : Word (owners (atStage d t)).length) :
    BlockCertificate q (atStage d t) z (addresses (2^p)) 0 L 72
      (slotCenter (atStage d t) z) (slotScore (atStage d t) z p) := by
  have r := stagePacked a.packing t
  have n : (atStage d t).axes.length = square L := a.count
  have v := packedVolume r
  rw [n] at v
  apply concreteBlocks (powPos _) v (physicalBand r z n) a.positive a.size
  intro i hi
  rw [← n] at hi
  cases locateSite r i hi with
  | intro s e =>
    exact slotSpread r.layout z e.right (a.room t h b s.x s.y e.left) (a.moments s.x s.y e.left)

theorem packedMass (a : PackedSchedule q d p L) : perWordMass q d := by
  apply enoughMass a.packing.layout
  intro t h b z
  exact countedBand (packedCertificate a h b z)

theorem fromPacked (a : Randomized (uniqueOn restricted3) q) :
    ∃ m, uniqueCorrect m q ∧ ∀ d (g : CNF d.n),
      (∀ b v, votedWitness q m d g b = some v → Sat g v) ∧
      (∀ p L, PackedSchedule q d p L → Legal d g → d.maps = [] →
        (∀ b : Bits, b.length = coinBudget q m d →
          let x := lastVote q (stageAllowance q m (votingScale q d)) m d b
          x.snd < threshold d ∧ x.fst.length < stageCap q d) ∧
        (Unique g → AtLeast 15 16 (coinBudget q m d)
          (fun b => ∃ v, votedWitness q m d g b = some v))) := by
  cases massRecovery a with
  | intro m h =>
    refine ⟨m,h.left,?_⟩
    intro base g
    have t := h.right base g
    exact ⟨t.left,fun _ _ r l z => t.right r.packing.layout l z (packedMass r)⟩
#print axioms packedCertificate
#print axioms packedMass
#print axioms fromPacked
end SatReview.Gen.Hist
