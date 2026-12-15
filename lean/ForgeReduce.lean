import ForgeDelivery
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
def reduceCode := filterCode ;; each 7 render ;; deliver

theorem formatOk (l : n ≤ d) (g : CNF n) (h : trueTriples g) (k : g.length ≤ d) (r : Bank) :
    Good d (each 7 render) (desk (front g) [] r)
      (buffer (compactList g []) g.length [] r) := by
  let v := compactList g []
  have u := renderAll l g h [] 0 r
  rw [Nat.add_zero] at u
  exact Walk.exit [v,[],tally g.length,[],[],[],[]] [] ([]::[]::r) u k

def unsorted (n : Nat) (s : Bits) (r : Bank) := desk [] s (tally n::r)

theorem reduceOk (l : n ≤ d) (g : CNF n) (h : trueTriples g) (k : g.length ≤ d) (r : Bank) :
    Good d reduceCode (unsorted n (back g [false]) r)
      (delivered (compactRows (keepLast g)) r) := by
  have t : trueTriples (keepLast g) := fun c p => h c (lastSubset g c p)
  have u := formatOk l _ t (Nat.le_trans (subsetLen g) k) (tally n::r)
  exact (filterOk l g h k (tally n::r)).next (u.next (deliverOk l (keepLast g) r))
#print axioms formatOk
#print axioms reduceOk
end SatReview.Gen.Hist.VM.Forge
