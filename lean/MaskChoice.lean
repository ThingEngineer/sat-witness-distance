import MaskCopyIndex
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def writeMask (b : Bool) := if b then spill 2 6 ;; put 6 true else put 6 false ;; put 6 false
def chosen (x : Aux) (b : Bool) := if b then x else Gen.inv root

theorem writeMaskOk {d : Nat} (x : Nat) (b : Bool) (g i n u v : Bits) (r : Bank)
    (hx : (evenKey x).length ≤ d) :
    Good d (writeMask b) (g::i::evenKey x::n::[]::u::v::r)
      (g::i::evenKey x::n::[]::u::signal (chosen (aux x) b) v::r) := by
  cases b with
  | false =>
    let p := [g,i,evenKey x,n,[],u]
    exact (write d p v r false).next (write d p (false::v) r false)
  | true =>
    have h0 := saveAt (i:=2) (j:=6) (F:=fun U V => g::i::U::n::[]::u::V::r)
      ⟨fun V => ⟨[g,i],n::[]::u::V::r,rfl,fun _ => rfl⟩,
       fun U => ⟨[g,i,U,n,[],u],r,rfl,fun _ => rfl⟩⟩ (evenKey x) (v) (hx)
    have h1 := write d [g,i,evenKey x,n,[],u] (packetWord (evenKey x) (v)) (r) true
    exact h0.next (h1)

theorem chooseMask {d : Nat} (x a j : Nat) (g i u v : Bits) (r : Bank)
    (hx : (evenKey x).length ≤ d) :
    Good d (Forge.fork 3 writeMask)
      (g::i::evenKey x::remaining a j::[]::u::v::r)
      (g::i::evenKey x::remaining a (j+1)::[]::u::
        signal (chosen (aux x) (digit a j)) v::r) :=
  pickBit [g,i,evenKey x] ([]::u::v::r) writeMask a j
    (writeMaskOk x _ g i _ u v r hx)
#print axioms writeMaskOk
#print axioms chooseMask
end SatReview.Gen.Hist.VM.Mask
