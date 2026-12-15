import MatrixSpec
namespace SatReview.Gen.Hist.VM.Matrix
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Read := fetch 10 5 ;; fetch 10 7 ;; Start.twin 9 6
theorem ReadOk {d : Nat} (g i o x k w s : Bits) (r : Bank)
    (a : k.length ≤ d) (b : w.length ≤ d) (c : x.length ≤ d) :
    Good d Read (g::i::[]::[]::[]::[]::[]::[]::o::x::(packetWord k (packetWord w s))::r)
      (g::i::[]::[]::[]::k::x::w::o::x::s::r) := by
  have h0 := fetchAt (i:=10) (j:=5) (F:=fun U V => g::i::[]::[]::[]::V::[]::[]::o::x::U::r)
    ⟨fun V => ⟨[g,i,[],[],[],V,[],[],o,x],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[],[],[]],[]::[]::o::x::U::r,rfl,fun _ => rfl⟩⟩ (k) ((packetWord w s)) (a)
  have h1 := fetchAt (i:=10) (j:=7) (F:=fun U V => g::i::[]::[]::[]::k::[]::V::o::x::U::r)
    ⟨fun V => ⟨[g,i,[],[],[],k,[],V,o,x],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[],[],[],k,[]],o::x::U::r,rfl,fun _ => rfl⟩⟩ (w) (s) (b)
  have h2 := twinOk (i:=8) (j:=5) (F:=fun U V => i::[]::[]::[]::k::V::w::o::U::s::r)
    ⟨fun V => ⟨[i,[],[],[],k,V,w,o],s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,[],[],[],k],w::o::U::s::r,rfl,fun _ => rfl⟩⟩
    (x) (g) (c)
  exact h0.next (h1.next (h2))
#print axioms ReadOk
end SatReview.Gen.Hist.VM.Matrix
