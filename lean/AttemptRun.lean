import AttemptTrim
namespace SatReview.Gen.Hist.VM.Attempt
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def single (m : Program) : Piece :=
  Flow.join splitP (Flow.join Keep (Flow.join (sizeP m.clock)
    (Flow.join Align (Flow.join splitP (Flow.join Trim (callP m))))))
def inlet (x b : Bits) (u : Nat) (r : Bank) :=
  []::[]::b::[]::tally u::[]::[]::[]::[]::x::r
def outlet (x b : Bits) (u : Nat) (v : Bool) (r : Bank) :=
  []::[]::[]::[v]::[]::[]::[]::b::tally u::x::r

theorem singleOk (m : Program) (x b : Bits) (u : Nat) (r : Bank)
    (h : fuel m x ≤ u) (l : u ≤ b.length) :
    Executes (single m) (inlet x b u r)
      (outlet x (b.drop u) u (BoostSAT.attempt m x (b.take u)) r) := by
  let a := b.take u
  let t := fuel m x
  let z := b.drop u
  let q := z::tally u::x::r
  have w : (a.take t).length = fuel m x :=
    blockLength (Nat.le_trans h (Nat.le_of_eq (blockLength l).symm))
  have p := splitOk [] b u [] ([]::x::r)
  have f := KeepOk z (tally u) a x r
  have c := measure m.clock x ([]::a::[]::q)
  have j := AlignOk x (tally t) a q
  have s := splitOk x a t z (tally u::x::r)
  have k := TrimOk x (a.drop t) (tally t) (a.take t) q
  have y := invoke m x (a.take t) w ([]::[]::[]::q)
  exact Flow.link p (Flow.link f (Flow.link c (Flow.link j (Flow.link s (Flow.link k y)))))
#print axioms singleOk
end SatReview.Gen.Hist.VM.Attempt
