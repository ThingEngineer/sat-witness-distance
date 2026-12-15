import CircuitFetch
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def copyBit (i : Nat) := Forge.fork 5 (put i)
theorem copy0 (d : Nat) (es : Entries) (x g b : Bits) (f : Bool) (r : Bank) :
    Good d (copyBit 9) (Ledger.input x es f (g::b::[]::r))
      ([]::x::[]::[]::[]::[]::Ledger.tape es::g::b::[f]::r) :=
  chooseBit [[],x,[],[],[]] [] (Ledger.tape es::g::b::[]::r) f (put 9)
    (Forge.write d [[],x,[],[],[],[],Ledger.tape es,g,b] [] r f)
theorem copy1 (d : Nat) (es : Entries) (x g b u : Bits) (f : Bool) (r : Bank) :
    Good d (copyBit 10) (Ledger.input x es f (g::b::u::[]::r))
      ([]::x::[]::[]::[]::[]::Ledger.tape es::g::b::u::[f]::r) :=
  chooseBit [[],x,[],[],[]] [] (Ledger.tape es::g::b::u::[]::r) f (put 10)
    (Forge.write d [[],x,[],[],[],[],Ledger.tape es,g,b,u] [] r f)
theorem copy2 (d : Nat) (es : Entries) (x g b u v : Bits) (f : Bool) (r : Bank) :
    Good d (copyBit 11) (Ledger.input x es f (g::b::u::v::[]::r))
      ([]::x::[]::[]::[]::[]::Ledger.tape es::g::b::u::v::[f]::r) :=
  chooseBit [[],x,[],[],[]] [] (Ledger.tape es::g::b::u::v::[]::r) f (put 11)
    (Forge.write d [[],x,[],[],[],[],Ledger.tape es,g,b,u,v] [] r f)
def get (i : Nat) := fetchKey ;; copyBit i ;; wipe 1
def load := Circuit.get 9 ;; Circuit.get 10 ;; fetchKey ;; copyBit 11 ;; lastKey
#print axioms copy0
#print axioms copy1
#print axioms copy2
end SatReview.Gen.Hist.VM.Circuit
