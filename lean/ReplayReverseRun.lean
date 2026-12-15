import ReplayDuplicate
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def orient := Flow.join Duplicate Flow.flipP
def rankBank (g i z o : Bits) (xs : Bus) (r : Bank) :=
  cellsLike g i z o (Roster.ticks xs.length) [] (Trial.pack xs.reverse []) ++ ([]::r)
theorem orientOk (g i z o : Bits) (xs : Bus) (r : Bank) (hx : Rebuild.positiveBus xs) :
    Executes orient (plainBank g i z o xs r) (rankBank g i z o xs r) := by
  let t := Roster.ticks xs.length
  let p := cellsLike g i z o t (Trial.pack xs []) [] ++ (t::r)
  have h : (Trial.pack xs []).length ≤ Flow.mass p := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have u : t.length ≤ Flow.mass p := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have l := Nat.le_of_succ_le (Nat.le_trans (Nat.le_of_eq (markersLen xs.length [false]).symm) u)
  have w := transfers xs (Bypass.signsReady hx h) g i z o t [] r []
  have b := Forge.Walk.exit (cellsLike g i z o t [] (Trial.pack xs.reverse [])) [] r w l
  exact Flow.link (DuplicateOk g i z o t (Trial.pack xs []) r) (Flow.charge b)
#print axioms orientOk
end SatReview.Gen.Hist.VM.Replay
