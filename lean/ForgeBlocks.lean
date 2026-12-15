import ForgeBudget
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
-- Register zero is always empty at block boundaries. Three more serve as local scratch.
structure Block where
  code : Listing
  bill : Nat → Nat
  paid : Budget bill

def unitBlock (P : Listing) (k : Nat) : Block := ⟨P,fun _ => k,Budget.fixed k⟩
def chain (p q : Block) : Block :=
  ⟨connect p.code q.code,_,together p.paid q.paid⟩
infixr:65 " ;; " => chain

def arena (x : Bank) : Bank := []::[]::[]::[]::x
structure Good (d : Nat) (p : Block) (x y : Bank) : Prop where
  sound : Runs p.code (arena x) (p.bill d) (arena y)

variable {d : Nat} {p q : Block} {x y z : Bank}
theorem Good.next (a : Good d p x y) (b : Good d q y z) : Good d (p ;; q) x z :=
  ⟨a.sound.thenRun b.sound⟩

def pass := unitBlock [] 0
theorem idle (d : Nat) (x : Bank) : Good d pass x x := ⟨Route.stay _⟩

def put (i : Nat) (b : Bool) := unitBlock (push (i+4) b) 1
def eat (i : Nat) := unitBlock (discard (i+4)) 1
theorem write (d : Nat) (x : Bank) (a : Bits) (r : Bank) (b : Bool) :
    Good d (put x.length b) (x++(a::r)) (x++((b::a)::r)) :=
  ⟨pushRun (arena x) a r b⟩
theorem dropBit (d : Nat) (x : Bank) (a : Bits) (r : Bank) (b : Bool) :
    Good d (eat x.length) (x++((b::a)::r)) (x++(a::r)) :=
  ⟨discardRun (arena x) a r b⟩
#print axioms Good.next
#print axioms idle
#print axioms write
#print axioms dropBit
end SatReview.Gen.Hist.VM.Forge
