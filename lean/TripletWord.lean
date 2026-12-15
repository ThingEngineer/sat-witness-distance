import TripletInner
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def read (j k : Nat) := fetch j 2 ;; shiftWord 2 k
theorem revShort {d : Nat} {w : Bits} (h : w.length ≤ d) : (rev w []).length ≤ d := by
  rw [revLen]
  exact h
theorem revPacket (w s : Bits) : frame w s = packetWord (rev w []) s := by
  rw [packetWord,undo]
#print axioms revShort
#print axioms revPacket
end SatReview.Gen.Hist.VM.Triplet
