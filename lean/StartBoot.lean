import StartLock
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def beginAt (g s u : Bits) (r : Bank) :=
  g::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::s::u::[]::[]::r

def backwards (j : Nat) := ownerBits ((allocBits j).value ++ [R])
def building (j : Nat) (g b s u : Bits) (r : Bank) :=
  tape (labels j) g::valKey (j+1)::[]::[]::[]::[]::[]::[]::[]::[]::b::s::u::
    markers j [false]::backwards j::r
def bootCode := eat 11 ;; fetch 12 10 ;; spill 10 12 ;; put 1 true ;; put 1 true ;; put 13 false ;; put 14 false ;; put 14 false ;; put 14 true

theorem bootOk {d v : Nat} (l : (Forge.binary v).length ≤ d)
    (e : Nat) (g s u : Bits) (r : Bank) :
    Good d bootCode (beginAt g (unary (e+1) s) (putNumber v u) r)
      (building 0 g (Forge.binary v) (unary e s) (putNumber v u) r) := by
  have h0 := dropBit d [g,[],[],[],[],[],[],[],[],[],[]] (unary e s) (putNumber v u::[]::[]::r) true
  have h1 := fetchAt (i:=12) (j:=10) (F:=fun U V => g::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::unary e s::U::[]::[]::r)
    ⟨fun V => ⟨[g,[],[],[],[],[],[],[],[],[],V,unary e s],[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[],[],[],[],[],[],[],[],[]],unary e s::U::[]::[]::r,rfl,fun _ => rfl⟩⟩ (Forge.binary v) (u) (l)
  have h2 := saveAt (i:=10) (j:=12) (F:=fun U V => g::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::unary e s::V::[]::[]::r)
    ⟨fun V => ⟨[g,[],[],[],[],[],[],[],[],[]],unary e s::V::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,[],[],[],[],[],[],[],[],[],U,unary e s],[]::[]::r,rfl,fun _ => rfl⟩⟩ (Forge.binary v) (u) (l)
  have h3 := write d [g] ([]) ([]::[]::[]::[]::[]::[]::[]::[]::Forge.binary v::unary e s::putNumber v u::[]::[]::r) true
  have h4 := write d [g] ([true]) ([]::[]::[]::[]::[]::[]::[]::[]::Forge.binary v::unary e s::putNumber v u::[]::[]::r) true
  have h5 := write d [g,valKey 1,[],[],[],[],[],[],[],[],Forge.binary v,unary e s,putNumber v u] ([]) ([]::r) false
  have h6 := write d [g,valKey 1,[],[],[],[],[],[],[],[],Forge.binary v,unary e s,putNumber v u,[false]] ([]) (r) false
  have h7 := write d [g,valKey 1,[],[],[],[],[],[],[],[],Forge.binary v,unary e s,putNumber v u,[false]] ([false]) (r) false
  have h8 := write d [g,valKey 1,[],[],[],[],[],[],[],[],Forge.binary v,unary e s,putNumber v u,[false]] ([false,false]) (r) true
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6.next (h7.next (h8))))))))

theorem backwardsStep (j : Nat) :
    backwards (j+1) = token (valKey (j+1)) (backwards j) := by
  have a : (allocBits (j+1)).value = plain (allocBits j).next :: (allocBits j).value := rfl
  rw [backwards,a,(bitsInfo j (fun _ => false)).left]
  rfl
#print axioms bootOk
#print axioms backwardsStep
end SatReview.Gen.Hist.VM.Start
