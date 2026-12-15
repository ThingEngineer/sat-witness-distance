import MapRankProduct
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def compare : Piece := ⟨cmp.code,Forge.price cmp⟩
def get : Piece := ⟨MapRank.lookup.code,Forge.price MapRank.lookup⟩
theorem order (i j : Nat) (r : Bank) :
    Executes MapRank.compare (Forge.binary i::Forge.binary j::[]::r)
      ([]::[]::[decide (i < j)]::r) := by
  let a := Forge.binary i::Forge.binary j::[]::r
  exact Flow.charge (cmpOk i j r (Flow.field (x:=a) (.head _)) (Flow.field (x:=a) (.tail _ (.head _))))
theorem indexed (xs : List Nat) (i : Nat) (h : i < xs.length) (f s z : Bits) (r : Bank) :
    Executes MapRank.get (Quotas.desk (MapRank.head f s) (list xs z) i r)
      (found f s z (Forge.binary (xs.getD i 0)) r) := by
  let a := Quotas.desk (MapRank.head f s) (list xs z) i r
  exact Flow.charge (lookupOk f s z r xs i h (Flow.field (x:=a) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
def useIndex := Flow.join CompareIn (Flow.join MapRank.compare
  (Flow.join LookupIn (Flow.join MapRank.get Keep)))
theorem position (xs : List Nat) (i : Nat) (h : i < xs.length) (a q x p : Nat) (z : Bits) (r : Bank) :
    Executes useIndex (CompareInInput (Forge.binary a) (Roster.ticks i) (list xs z)
      (Forge.binary q) (Roster.ticks p) (Forge.binary x) (Roster.ticks xs.length) r)
      (MapRank.stop (xs.getD i 0) q x a p xs.length z r) := by
  let f := [decide (a < q)]
  let s := Forge.binary a
  let n := Roster.ticks i
  let t := list xs z
  let g := Forge.binary q
  let u := Roster.ticks p
  let w := Forge.binary x
  let b := Roster.ticks xs.length
  have j := CompareInOk s n t g u w b r
  have l := LookupInOk f s n t g u w b r
  have y := indexed xs i h f s z ([]::g::u::w::b::[]::r)
  exact Flow.link j (Flow.link (order a q (s::n::[]::[]::[]::t::g::u::w::b::[]::r))
    (Flow.link l (Flow.link y (KeepOk _ f s z g u w b r))))
#print axioms order
#print axioms indexed
#print axioms position
end SatReview.Gen.Hist.VM.MapRank
