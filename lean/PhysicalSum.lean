import OwnerChunk
namespace SatReview.Gen.Hist
open Names
-- Evaluate the actual cached scorer at an address with only one chunk set.
-- The baseline is counted once per chunk and is corrected at the center.
def slotScore (d : Input) (z : Word (owners d).length) (p i v : Nat) :=
  cachedLoss d z (2*placeChunk p i v)

def slotCenter (d : Input) (z : Word (owners d).length) :=
  (owners d).length + (d.axes.length-1)*cachedLoss d z 0

variable {d : Input} {p L : Nat}

theorem evenLossSum (d : Input) (z : Word (owners d).length) (t : Nat) :
    sumFirst (fun k => chargeAt d z k t) (record d).next = cachedLoss d z (2*t) := by
  rw [cacheEq,computeEq]
  exact partitionLoss d z (evenScore d t)

theorem physicalSum (a : PackedPairs d p) (z : Word (owners d).length) (t : Nat) :
    cachedLoss d z (2*t) + slotCenter d z = (owners d).length +
      sumFirst (fun i => slotScore d z p i (unpackBlocks (2^p) d.axes.length t i)) d.axes.length := by
  have h := chunkTotal (chargeAt d z) (fun k l => localOwner a z l) t
  have q := sumCongr _ _ d.axes.length
    (fun i _ => evenLossSum d z (placeChunk p i (unpackBlocks (2^p) d.axes.length t i)))
  rw [q,evenLossSum,evenLossSum,Nat.mul_zero] at h
  unfold slotScore slotCenter
  rw [h,Nat.add_left_comm]

theorem physicalBand (a : PackedPairs d p) (z : Word (owners d).length)
    (e : d.axes.length = square L) :
    matchesBand d z (2^p) L (slotCenter d z) (slotScore d z p) := by
  intro j _
  have h := physicalSum a z j
  rw [e] at h
  exact bandTranslate _ h

theorem physicalCoverage (a : PackedPairs d p) (z : Word (owners d).length)
    (e : d.axes.length = square L) :
    2^(d.r-1) = extremes errorCap d z +
      (repeatCount (addresses (2^p)) 0 (square L)).total
        (fun x => middleBit (scoreBand (square L) (slotCenter d z) (errorCap d)
          (slotScore d z p) x)) :=
  coversLoss (powPos _) (by rw [← e]; exact packedVolume a) (physicalBand a z e)

theorem stagePacked (a : PackedPairs d p) (x : HistoryState) :
    PackedPairs (atStage d x) p := ⟨stageLayout a.layout x,a.widths,a.filled,a.nonempty⟩
#print axioms evenLossSum
#print axioms physicalSum
#print axioms physicalBand
#print axioms physicalCoverage
#print axioms stagePacked
end SatReview.Gen.Hist
