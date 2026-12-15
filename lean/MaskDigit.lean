import CanopyMachine
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def skipOne := Forge.fork 3 (fun _ => pass)
theorem skipOneOk (d : Nat) (g i x : Bits) (v j : Nat) (r : Bank) :
    Good d skipOne (g::i::x::remaining v j::r)
      (g::i::x::remaining v (j+1)::r) :=
  pickBit [g,i,x] r (fun _ => pass) v j (idle _ _)

theorem scan (d : Nat) (g i x : Bits) (v j : Nat) (m : Bits) (r : Bank) :
    Forge.Walk d 4 skipOne j (g::i::x::Forge.binary v::markers j m::r)
      (g::i::x::remaining v j::m::r) := by
  induction j generalizing m with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    rw [← markersSucc]
    exact (ih (true::m)).append (once [g,i,x,remaining v j] m r
      (skipOneOk d g i x v j (m::r)))

theorem scans {d j : Nat} (h : j ≤ d) (g i x : Bits) (v : Nat) (r : Bank) :
    Good d (each 4 skipOne) (g::i::x::Forge.binary v::markers j [false]::r)
      (g::i::x::remaining v j::[]::r) :=
  Forge.Walk.exit [g,i,x,remaining v j] [] r (scan d g i x v j [false] r) h
#print axioms skipOneOk
#print axioms scan
#print axioms scans
end SatReview.Gen.Hist.VM.Mask
