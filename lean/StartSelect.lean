import StartDigits
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def pickY (b : Bool) := if b then twin 5 6 else twin 4 6
def yID (e : Nat) (b : Bool) := if b then e+2 else e+1
def cID (e : Nat) : Nat → Nat
  | 0 => e+2
  | j+1 => freshAt e j+4

theorem carryId (e j : Nat) : carryAt e j = plain (cID e j) := by cases j <;> rfl
theorem digitId (e v j : Nat) : digitWire e v j = plain (yID e (digit v j)) := by
  unfold digitWire constWire yID
  cases digit v j <;> rfl

def lane (g : Bits) (i c : Nat) (x : Wire) (e : Nat) (a t : Bits) (r : Bank) :=
  g::valKey i::valKey c::digitsOf x::valKey (e+1)::valKey (e+2)::a::[]::[]::[]::t::r

theorem selectOk {d e : Nat} (h : K (e+2) ≤ d)
    (i c : Nat) (x : Wire) (g : Bits) (v j : Nat) (r : Bank) :
    Good d (Forge.fork 10 pickY) (lane g i c x e [] (remaining v j) r)
      (lane g i c x e (valKey (yID e (digit v j))) (remaining v (j+1)) r) := by
  apply pickBit [g,valKey i,valKey c,digitsOf x,valKey (e+1),valKey (e+2),[],[],[],[]] r pickY v j
  cases digit v j
  · have h0 := twinOk (i:=3) (j:=5) (F:=fun U V => valKey i::valKey c::digitsOf x::U::valKey (e+2)::V::[]::[]::[]::remaining v (j+1)::r)
      ⟨fun V => ⟨[valKey i,valKey c,digitsOf x],valKey (e+2)::V::[]::[]::[]::remaining v (j+1)::r,rfl,fun _ => rfl⟩,
       fun U => ⟨[valKey i,valKey c,digitsOf x,U,valKey (e+2)],[]::[]::[]::remaining v (j+1)::r,rfl,fun _ => rfl⟩⟩
      (valKey (e+1)) (g) (keyShort (earlier h))
    exact h0
  · have h0 := twinOk (i:=4) (j:=5) (F:=fun U V => valKey i::valKey c::digitsOf x::valKey (e+1)::U::V::[]::[]::[]::remaining v (j+1)::r)
      ⟨fun V => ⟨[valKey i,valKey c,digitsOf x,valKey (e+1)],V::[]::[]::[]::remaining v (j+1)::r,rfl,fun _ => rfl⟩,
       fun U => ⟨[valKey i,valKey c,digitsOf x,valKey (e+1),U],[]::[]::[]::remaining v (j+1)::r,rfl,fun _ => rfl⟩⟩
      (valKey (e+2)) (g) (keyShort h)
    exact h0
#print axioms carryId
#print axioms digitId
#print axioms selectOk
end SatReview.Gen.Hist.VM.Start
