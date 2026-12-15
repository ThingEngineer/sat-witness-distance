import CanopyLeaves
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def leaf := simple 1 false true ;; Grove.push ;; put 8 true

theorem leafOk {d i : Nat} (h : K i ≤ d) (g u v a b : Bits) (r : Bank) :
    Forge.Walk d 7 leaf 1 (station g i u v ++ ((true::a)::b::r))
      (station (pushGate (.alloc (liftA (aux i))) g) (i+1) u (signal (aux i) v) ++
        (a::(true::b)::r)) := by
  let t := pushGate (.alloc (liftA (aux i))) g
  let z := station t (i+1) u (signal (aux i) v)
  have p := simpleOk (i:=1) (r:=evenKey i::[]::[]::[]::u::v::a::b::r)
    (liftA (aux i)) g false ⟨[],[]::[]::[]::u::v::a::b::r,rfl,rfl⟩ (evenShort h)
  have q := pushOk h root root (Nat.zero_le _) (Nat.zero_le _) t u v (a::b::r)
  exact once (station g i u v) a (b::r)
    (p.next (q.next (write d (z++[a]) b r true)))
#print axioms leafOk
end SatReview.Gen.Hist.VM.Canopy
