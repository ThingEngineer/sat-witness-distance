import ReplayZeros
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def addZero : Piece := ⟨Zeros.code,Forge.price Zeros⟩
def send := Flow.join SendA (Flow.join SendB addZero)
def extra (j : Bits) (f u : Bits) (r : Bank) :=
  j::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::f::u::r
theorem sendOk (g i z o m x j f u : Bits) (r : Bank) :
    Executes send (SendAInput g i z o m x j f u r)
      (Rebuild.home g i z o (packetWord z (packetWord z x)) (true::m) j (f::u::r)) := by
  have a := SendAOk g i z o m x j f u r
  have b := SendBOk g i z o j x (true::m) f u r
  let p := Rebuild.home g i z o x (true::m) j (f::u::r)
  have w : z.length ≤ Flow.mass p := by
    apply Flow.field
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  exact Flow.link a (Flow.link b (Flow.charge (ZerosOk j g i z o x (true::m) f u r w)))

theorem reverseExt (e : Nat) :
    (extended e).reverse = plain (e+1)::plain (e+1)::(rankBus e).reverse := by
  have eqn (xs ys zs : Bus) :
      List.reverseAux (xs++ys) zs = List.reverseAux ys (List.reverseAux xs zs) := by
    induction xs generalizing zs with
    | nil => rfl
    | cons x _ ih => exact ih (x::zs)
  rw [extended,constantsAt,List.reverse,eqn]
  rfl

theorem place (e : Nat) (g f u : Bits) (j : Nat) (r : Bank) :
    Executes send (rankBank g (valKey (lengthID e)) (valKey (e+1)) (valKey (e+2))
      (rankBus e) (extra (Roster.ticks j) f u r))
      (Rebuild.bank e (lengthID e) (e+2) j (extended e) g (f::u::r)) := by
  rw [rankBank,rankLength,Rebuild.bank,reverseExt]
  exact sendOk _ _ _ _ _ _ _ _ _ _
#print axioms sendOk
#print axioms reverseExt
#print axioms place
end SatReview.Gen.Hist.VM.Replay
