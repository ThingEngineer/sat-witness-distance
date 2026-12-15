import MapRankParts
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def machine := Flow.join Load (Flow.join LongDiv.machine (Flow.join useIndex endCodeP))
def input (w : Nat) (m : MapData) (x : Nat) (z : Bits) (r : Bank) :=
  LoadInput (Forge.binary x) (Roster.ticks m.kept.length) (list m.kept z)
    (Forge.binary m.q) (Roster.ticks (2^w)) r
theorem compute {w : Nat} {m : MapData} (h : Table w m) (x : Nat) (z : Bits) (r : Bank) :
    Executes machine (MapRank.input w m x z r) (result (phi w m x) z r) := by
  let b := m.kept.length
  let i := x%b
  let a := x/b
  let p := 2^w
  let t := list m.kept z
  let g := Forge.binary m.q
  let u := Roster.ticks p
  let y := Forge.binary x
  let k := Roster.ticks b
  have j := LoadOk y k t g u r
  have v := LongDiv.encoded h.pos x [] ([]::t::g::u::y::k::[]::r)
  have l := position m.kept i (Nat.mod_lt _ h.pos) a m.q x p z r
  rw [← LongDiv.correct h x]
  exact Flow.link j (Flow.link v (Flow.link l (MapRank.finish _ _ _ _ _ _ h.size z r)))
theorem exactMap {w : Nat} {m : MapData} (h : Table w m) (x : Nat) (z : Bits) (r : Bank)
    (coins : Bits) :
    run (Flow.program machine) (VM.pack (arena (MapRank.input w m x z r))) coins =
      (true,VM.pack (arena (result (phi w m x) z r))) :=
  Flow.execute (compute h x z r) coins
#print axioms compute
#print axioms exactMap
end SatReview.Gen.Hist.VM.MapRank
