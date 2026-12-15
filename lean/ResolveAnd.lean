import ResolveNextCopy
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def combine := binaryOp and2 2 9 true true ;; wipe 2 ;; wipe 9 ;; Start.twin 1 2 ;; Start.advance 1
theorem AndOk {d : Nat} (i : Nat) (g z w s : Bits) (c : Wire) (r : Bank)
    (hi : K (i+2) ≤ d) (hc : (digitsOf c).length ≤ d) :
    Good d combine (g::valKey (i+1)::digitsOf c::z::w::[]::[]::[]::s::valKey i::[]::r)
      (pushGate (.logic and2 (Start.high c) (plain i) (i+1)) g::valKey (i+2)::valKey (i+1)::z::w::[]::[]::[]::s::[]::[]::r) := by
  have h0 := binaryOk (i:=2) (j:=9) (r:=valKey (i+1)::digitsOf c::z::w::[]::[]::[]::s::valKey i::[]::r)
    and2 (Start.high c) (plain i) (i+1) (g)
    ⟨[valKey (i+1)],z::w::[]::[]::[]::s::valKey i::[]::r,rfl,rfl⟩
    ⟨[valKey (i+1),digitsOf c,z,w,[],[],[],s],[]::r,rfl,rfl⟩
    ⟨[],digitsOf c::z::w::[]::[]::[]::s::valKey i::[]::r,rfl,rfl⟩
    (hc) (keyShort (Start.earlier (Start.earlier hi))) (keyShort (Start.earlier hi))
  have h1 := clearAt [pushGate (.logic and2 (Start.high c) (plain i) (i+1)) g,valKey (i+1)] (digitsOf c) (z::w::[]::[]::[]::s::valKey i::[]::r) (hc)
  have h2 := clearAt [pushGate (.logic and2 (Start.high c) (plain i) (i+1)) g,valKey (i+1),[],z,w,[],[],[],s] (valKey i) ([]::r) (keyShort (Start.earlier (Start.earlier hi)))
  have h3 := twinOk (i:=0) (j:=1) (F:=fun U V => U::V::z::w::[]::[]::[]::s::[]::[]::r)
    ⟨fun V => ⟨[],V::z::w::[]::[]::[]::s::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U],z::w::[]::[]::[]::s::[]::[]::r,rfl,fun _ => rfl⟩⟩
    (valKey (i+1)) (pushGate (.logic and2 (Start.high c) (plain i) (i+1)) g) (keyShort (Start.earlier hi))
  have h4 := advanceOk (i:=i+1) (hi) [pushGate (.logic and2 (Start.high c) (plain i) (i+1)) g] (valKey (i+1)::z::w::[]::[]::[]::s::[]::[]::r)
  exact h0.next (h1.next (h2.next (h3.next (h4))))
#print axioms AndOk
end SatReview.Gen.Hist.VM.Resolve
