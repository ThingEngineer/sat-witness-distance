import ForgeCount
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def twiceTo (j : Nat) := fork 0 (fun v => put j v ;; put j v)
def loadSigns := twiceTo 2 ;; twiceTo 3 ;; twiceTo 4
def line (a b x y z t : Bits) (r : Bank) := a::b::x::y::z::[]::[]::[]::[]::t::r
theorem signsOk (d : Nat) (x y z : Bool) (a b t : Bits) (r : Bank) :
    Good d loadSigns (line (x::y::z::a) b [] [] [] t r)
      (line a b [x,x] [y,y] [z,z] t r) := by
  let u := []::[]::[]::[]::t::r
  have p := chooseBit [] (y::z::a) (b::[]::[]::[]::u) x (fun v => put 2 v ;; put 2 v)
    ((write d [y::z::a,b] [] ([]::[]::u) x).next (write d [y::z::a,b] [x] ([]::[]::u) x))
  have q := chooseBit [] (z::a) (b::[x,x]::[]::[]::u) y (fun v => put 3 v ;; put 3 v)
    ((write d [z::a,b,[x,x]] [] ([]::u) y).next (write d [z::a,b,[x,x]] [y] ([]::u) y))
  have z1 := chooseBit [] a (b::[x,x]::[y,y]::[]::u) z (fun v => put 4 v ;; put 4 v)
    ((write d [a,b,[x,x],[y,y]] [] u z).next (write d [a,b,[x,x],[y,y]] [z] u z))
  exact p.next (q.next z1)

def stamp := literalCode 1
theorem stampOk {d : Nat} (i : Nat) (l : i < d) (v : Bool) (a x y z t : Bits) (r : Bank) :
    Good d (stamp v ;; increment 1) (line a (binary i) x y z t r)
      (line a (binary (i+1)) x y z (packetWord (v::binary i) t) r) :=
  (emitAt (Nat.le_refl d) (⟨⟨i,l⟩,v⟩ : Lit d) [a] [x,y,z,[],[],[],[]] t r rfl).next
    (incrementOk (Nat.le_of_lt l) [a] (x::y::z::[]::[]::[]::[]::packetWord (v::binary i) t::r))
#print axioms signsOk
#print axioms stampOk
end SatReview.Gen.Hist.VM.Forge
