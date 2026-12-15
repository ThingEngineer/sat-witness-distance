import ForgePush
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def free := wipe 4 ;; wipe 5 ;; wipe 6
theorem freeOk {n d : Nat} (l : n ≤ d) (x y z : Lit n) (v0 v1 v2 v3 : Bits) (r : Bank) :
    Good d free (v0::v1::v2::v3::(signed x)::(signed y)::(signed z)::r)
      (v0::v1::v2::v3::[]::[]::[]::r) := by
  exact (clearAt [v0,v1,v2,v3] (signed x) ((signed y)::(signed z)::r) (litBound l x)).next (
    (clearAt [v0,v1,v2,v3,[]] (signed y) ((signed z)::r) (litBound l y)).next (
    clearAt [v0,v1,v2,v3,[],[]] (signed z) (r) (litBound l z)))

def forget := wipe 1 ;; wipe 2 ;; wipe 3
theorem forgetOk {n d : Nat} (l : n ≤ d) (x y z : Lit n) (v0 : Bits) (r : Bank) :
    Good d forget (v0::(signed x)::(signed y)::(signed z)::r)
      (v0::[]::[]::[]::r) := by
  exact (clearAt [v0] (signed x) ((signed y)::(signed z)::r) (litBound l x)).next (
    (clearAt [v0,[]] (signed y) ((signed z)::r) (litBound l y)).next (
    clearAt [v0,[],[]] (signed z) (r) (litBound l z)))
#print axioms freeOk
#print axioms forgetOk
end SatReview.Gen.Hist.VM.Forge
