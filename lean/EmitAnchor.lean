import EmitParity
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def drain (g u o : Bits) (r : Bank) : Bank := g::[]::[]::[]::[]::u::[]::[]::[]::[]::[]::o::[]::[]::r
def padding (p : Bool) : Bus := if p then [] else [R]
def seed (p : Bool) := if p then pass else put 11 false ;; put 11 true
def addAnchor := put 11 false ;; Forge.fork 2 seed

theorem seedOk (d : Nat) (p : Bool) (g u : Bits) (r : Bank) :
    Good d (seed p) (drain g u [false] r)
      (drain g u (ownerBits (padding p)) r) := by
  cases p
  · exact (write d [g,[],[],[],[],u,[],[],[],[],[]] [false] ([]::[]::r) false).next
      (write d [g,[],[],[],[],u,[],[],[],[],[]] [false,false] ([]::[]::r) true)
  · exact idle _ _

theorem anchorOk (d : Nat) (p : Bool) (g u : Bits) (r : Bank) :
    Good d addAnchor (prepare g u p r) (drain g u (ownerBits (padding p)) r) := by
  have f := write d [g,[],[p],[],[],u,[],[],[],[],[]] [] ([]::[]::r) false
  exact f.next (chooseBit [g,[]] [] ([]::[]::u::[]::[]::[]::[]::[]::[false]::[]::[]::r) p seed (seedOk d p g u r))
#print axioms seedOk
#print axioms anchorOk
end SatReview.Gen.Hist.VM.Emit
