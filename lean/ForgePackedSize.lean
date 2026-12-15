import ForgeDataSize
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def cellCost (a t : Nat) := 2*a+1+t
def fieldsCost (a n b c t : Nat) :=
  4+cellCost a (9+cellCost n (cellCost b (1+cellCost c t)))

theorem frameCost (x : Bits) (r : Bank) :
    (pack (x::r)).length = cellCost x.length (pack r).length := frameLength x (pack r)

theorem emptyCost (r : Bank) : (pack ([]::r)).length = 1+(pack r).length :=
  frameCost [] r

theorem packedSize (rs : Rows) (xs : Bus) (r : Bank) :
    (pack (arena (records rs xs r))).length =
    fieldsCost (4*rs.length+1) xs.length (ownerBits xs).length (Gen.room xs+1) (pack r).length := by
  unfold arena records beginRows rowBank line ownership
  repeat rw [emptyCost]
  rw [frameCost,signsSize]
  have e : binary 0 = [] := rfl
  rw [e]
  repeat rw [emptyCost]
  rw [frameCost,tallyLen,frameCost,emptyCost,frameCost,markersLen]
  unfold fieldsCost
  repeat rw [← Nat.add_assoc]
  rfl

theorem cellMono {x y u v : Nat} (a : x ≤ y) (b : u ≤ v) :
    cellCost x u ≤ cellCost y v := Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 2 a)) b
theorem fieldsMono {a b c d t x y z w s : Nat}
    (h : a ≤ x) (i : b ≤ y) (j : c ≤ z) (k : d ≤ w) (l : t ≤ s) :
    fieldsCost a b c d t ≤ fieldsCost x y z w s :=
  Nat.add_le_add_left (cellMono h (Nat.add_le_add_left
    (cellMono i (cellMono j (Nat.add_le_add_left (cellMono k l) 1))) 9)) 4
#print axioms frameCost
#print axioms emptyCost
#print axioms packedSize
#print axioms cellMono
#print axioms fieldsMono
end SatReview.Gen.Hist.VM.Forge
