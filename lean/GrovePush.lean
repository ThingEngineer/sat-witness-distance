import GroveStep
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def push := spill 1 6 ;; put 6 true ;; wipe 2 ;; wipe 3 ;; bump
theorem pushOk {i d : Nat} (hi : K i ≤ d) (x y : Aux) (hx : short d x) (hy : short d y)
    (g u v : Bits) (r : Bank) :
    Good d push (node g i x y (u::v::r))
      (g::evenKey (i+1)::[]::[]::[]::u::signal (aux i) v::r) := by
  have endStep := bumpOk hi g ([]::[]::[]::u::signal (aux i) v::r)
  have h0 := saveAt (i:=1) (j:=6) (F:=fun U V => g::U::keyA x::keyA y::[]::u::V::r)
    ⟨fun V => ⟨[g],keyA x::keyA y::[]::u::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,U,keyA x,keyA y,[],u],r,rfl,fun _ => rfl⟩⟩ (evenKey i) (v) (evenShort hi)
  have h1 := write d [g,evenKey i,keyA x,keyA y,[],u] (packetWord (evenKey i) (v)) (r) true
  have h2 := clearAt [g,evenKey i] (keyA x) (keyA y::[]::u::(true::packetWord (evenKey i) (v))::r) (hx)
  have h3 := clearAt [g,evenKey i,[]] (keyA y) ([]::u::(true::packetWord (evenKey i) (v))::r) (hy)
  exact h0.next (h1.next (h2.next (h3.next endStep)))
#print axioms pushOk
end SatReview.Gen.Hist.VM.Grove
