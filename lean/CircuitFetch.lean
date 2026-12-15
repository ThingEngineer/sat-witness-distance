import CircuitSpec
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def room (es : Entries) (g : Bits) (r : Bank) : Bank :=
  []::[]::[]::[]::[]::[]::Ledger.tape es::g::r
def fetchKey := fetch 7 1 ;; put 5 false ;; Ledger.program
theorem keyOk {d : Nat} (es : Entries) (x g : Bits) (r : Bank)
    (l : x.length ≤ d) (p : (Ledger.tape es).length ≤ d) :
    Good d fetchKey (Circuit.room es (packetWord x g) r)
      (Ledger.input x es (Ledger.find x false es) (g::r)) := by
  have h0 := fetchAt (i:=7) (j:=1) (F:=fun U V => []::V::[]::[]::[]::[]::(Ledger.tape es)::U::r)
    ⟨fun V => ⟨[[],V,[],[],[],[],(Ledger.tape es)],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],[]::[]::[]::[]::(Ledger.tape es)::U::r,rfl,fun _ => rfl⟩⟩ (x) (g) (l)
  have h1 := Forge.write d [[],x,[],[],[]] ([]) ((Ledger.tape es)::g::r) false
  exact h0.next (h1.next (Ledger.lookupOk x es false (g::r) l p))
def lastKey := fetch 7 2
theorem lastOk {d : Nat} (x y t g : Bits) (r : Bank) (l : y.length ≤ d) :
    Good d lastKey ([]::x::[]::[]::[]::[]::t::(packetWord y g)::r)
      ([]::x::y::[]::[]::[]::t::g::r) := by
  have h0 := fetchAt (i:=7) (j:=2) (F:=fun U V => []::x::V::[]::[]::[]::t::U::r)
    ⟨fun V => ⟨[[],x,V,[],[],[],t],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],x],[]::[]::[]::t::U::r,rfl,fun _ => rfl⟩⟩ (y) (g) (l)
  exact h0
#print axioms keyOk
#print axioms lastOk
end SatReview.Gen.Hist.VM.Circuit
