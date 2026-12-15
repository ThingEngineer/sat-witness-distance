import SocketJoin
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def allowance (s p : Nat) := Roster.limit s p + 2*p

theorem enough {s i j p : Nat} {ys : List Nat} (h : FitsAll i j (Roster.limit s p) ys)
    (l : 2^j ≤ p) : K ((selection j ys i).next+j) ≤ allowance s p := by
  have z : (selection j ys i).next ≤ secondKey j i + 2^j*j := by
    have t := columnsBound (Mask.values j i ys) (leafNames j i).len
      (secondKey j i) (List.range j)
    rw [rangeSize] at t
    exact t
  have b := Nat.le_trans (kMono z) h.right
  have r := Nat.le_trans (Nat.le_of_lt (Walsh.expLarge j)) l
  have grow (k : Nat) : K (k+j) = K k + 2*j := by
    rw [K,K,Nat.mul_add,Nat.add_comm (2*k) (2*j),Nat.add_assoc,Nat.add_comm (2*j)]
  rw [grow,allowance]
  exact Nat.add_le_add b (Nat.mul_le_mul_left 2 r)

theorem priceLookup : Forge.price lookupCode = ⟨2922,4⟩ := by
  rw [lookupCode,seqC,Roster.selectPrice,portsCode,seqC,orientCode,seqC,seqC,seqC,
    mulC,mulC,mulC,putPort,seqC,choiceC]
  rfl

def paid (L : Nat) : Budget (fun s => allowance s (Canopy.period L s)) :=
  together (Roster.cost L) ((Budget.fixed 2).mul (periodPolynomial (Budget.size.power 8) L))
def lookupFee (L : Nat) := applyBudget (Forge.price lookupCode) (paid L)
def lookupMachine (L : Nat) := timedDevice lookupCode.code (lookupFee L).clock
#print axioms enough
#print axioms priceLookup
end SatReview.Gen.Hist.VM.Socket
