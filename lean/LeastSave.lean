import LeastKeep
namespace SatReview.Gen.Hist.VM.Least
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def desk (x m s u : Bits) (r : Bank) := []::[]::[]::[]::[]::[]::[]::x::[]::[]::[]::[]::m::s::u::r
def choice (v : Bool) := if v then Keep else pass
def save := Forge.fork 1 choice
def lower : Forge.Block := ⟨rebase 7 Character.countCode,_,lin 4 3⟩
def unit := put 1 true ;; Triplet.code ;; Least.save ;; Least.lower
theorem saveOk {d : Nat} (v : Bool) (x m s u : Bits) (r : Bank)
    (p : x.length ≤ d) (q : u.length ≤ d) :
    Good d Least.save (Triplet.base v x [] m (s::u::r)) (desk x m s (Least.select v x u) r) := by
  apply chooseBit [[]] [] ([]::[]::[]::[]::[]::x::[]::[]::[]::[]::m::s::u::r) v choice
  cases v with
  | false => exact idle _ _
  | true => exact KeepOk x m s u r p q
theorem lowerOk {d : Nat} (x m s u : Bits) (r : Bank) (p : x.length ≤ d) :
    Good d Least.lower (desk x m s u r) (desk (Character.dec x) m s u r) :=
  ⟨runSafe [[],[],[],[],[],[],[]]
    (Character.downOk x ([]::[]::[]::m::s::u::r) p).sound⟩
#print axioms saveOk
#print axioms lowerOk
end SatReview.Gen.Hist.VM.Least
