import CircuitLoad
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def store (i : Nat) (v : Bool) := put 6 v ;; spill i 6 ;; put 6 true
def rest (k j : Bits) (es : Entries) (g b : Bits) (r : Bank) := cell k j es g b [] [] [] r
theorem add1 {d : Nat} (k j : Bits) (es : Entries) (g b : Bits) (v : Bool) (r : Bank)
    (l : k.length ≤ d) :
    Good d (store 1 v) (rest k j es g b r)
      (rest k j (Circuit.write k v es) g b r) := by
  have h0 := Forge.write d [[],k,j,[],[],[]] ((Ledger.tape es)) (g::b::[]::[]::[]::r) v
  have h1 := saveAt (i:=1) (j:=6) (F:=fun U V => []::U::j::[]::[]::[]::V::g::b::[]::[]::[]::r)
    ⟨fun V => ⟨[[]],j::[]::[]::[]::V::g::b::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U,j,[],[],[]],g::b::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (k) ((v::(Ledger.tape es))) (l)
  have h2 := Forge.write d [[],k,j,[],[],[]] (packetWord (k) ((v::(Ledger.tape es)))) (g::b::[]::[]::[]::r) true
  exact h0.next (h1.next (h2))
theorem add2 {d : Nat} (k j : Bits) (es : Entries) (g b : Bits) (v : Bool) (r : Bank)
    (l : j.length ≤ d) :
    Good d (store 2 v) (rest k j es g b r)
      (rest k j (Circuit.write j v es) g b r) := by
  have h0 := Forge.write d [[],k,j,[],[],[]] ((Ledger.tape es)) (g::b::[]::[]::[]::r) v
  have h1 := saveAt (i:=2) (j:=6) (F:=fun U V => []::k::U::[]::[]::[]::V::g::b::[]::[]::[]::r)
    ⟨fun V => ⟨[[],k],[]::[]::[]::V::g::b::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],k,U,[],[],[]],g::b::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (j) ((v::(Ledger.tape es))) (l)
  have h2 := Forge.write d [[],k,j,[],[],[]] (packetWord (j) ((v::(Ledger.tape es)))) (g::b::[]::[]::[]::r) true
  exact h0.next (h1.next (h2))
def clear := wipe 1 ;; wipe 2
theorem clearOk {d : Nat} (k j : Bits) (es : Entries) (g b : Bits) (r : Bank)
    (l : k.length ≤ d) (h : j.length ≤ d) :
    Good d Circuit.clear (rest k j es g b r) (desk es g b r) :=
  (clearAt [[]] k (j::[]::[]::[]::Ledger.tape es::g::b::[]::[]::[]::r) l).next
    (clearAt [[],[]] j ([]::[]::[]::Ledger.tape es::g::b::[]::[]::[]::r) h)
#print axioms add1
#print axioms add2
#print axioms clearOk
end SatReview.Gen.Hist.VM.Circuit
