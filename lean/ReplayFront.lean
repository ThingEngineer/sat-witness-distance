import ReplaySend
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pull : Piece := ⟨Extract.code,Forge.price Extract⟩
def build := Flow.join pull (Flow.join Move (Flow.join strip (Flow.join orient send)))
def space (j : Nat) (r : Bank) := Roster.ticks j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def prepared (e j : Nat) (g f : Bits) (v : HistoryState) (r : Bank) :=
  retained e g (f::historyBits v::[]::ownerBits (rankBus e).reverse::space j r)

theorem buildOk (e j : Nat) (g f : Bits) (v : HistoryState) (r : Bank) :
    Executes build (prepared e j g f v r)
      (Rebuild.bank e (lengthID e) (e+2) j (extended e) g (f::historyData v::r)) := by
  let i := valKey (lengthID e)
  let z := valKey (e+1)
  let o := valKey (e+2)
  let u := historyData v
  let b := ownerBits (rankBus e).reverse
  let m := Roster.ticks j
  let t := extra m f u r
  have l : (historyBits v).length ≤ Flow.mass (prepared e j g f v r) := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have p := Flow.charge (ExtractOk g i z o f (Forge.binary v.snd) u b m r
    (Nat.le_trans (encodedRoom v.snd u) l))
  have y := MoveOk g i z o f u b m r
  have a := stripOk g i z o (rankBus e) t
  have c := orientOk g i z o (rankBus e) t (signs e)
  exact Flow.link p (Flow.link y (Flow.link a (Flow.link c (place e g f u j r))))
#print axioms buildOk
end SatReview.Gen.Hist.VM.Replay
