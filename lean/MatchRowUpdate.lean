import MatchRowLoad
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Update := wipe 3 ;; wipe 2 ;; Start.twin 1 2 ;; put 4 true
theorem UpdateOk {d : Nat} (g i a x : Bits) (r : Bank)
    (p : a.length ≤ d) (q : x.length ≤ d) (l : i.length ≤ d) :
    Good d Update (g::i::a::x::[]::r)
      (g::i::i::[]::(true::[])::r) := by
  have h0 := clearAt [g,i,a] (x) ([]::r) (q)
  have h1 := clearAt [g,i] (a) ([]::[]::r) (p)
  have h2 := twinOk (i:=0) (j:=1) (F:=fun U V => U::V::[]::[]::r)
    ⟨fun V => ⟨[],V::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U],[]::[]::r,rfl,fun _ => rfl⟩⟩
    (i) (g) (l)
  have h3 := write d [g,i,i,[]] ([]) (r) true
  exact h0.next (h1.next (h2.next (h3)))
#print axioms UpdateOk
end SatReview.Gen.Hist.VM.MatchRow
