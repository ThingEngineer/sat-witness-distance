import GroveCouple
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def bump := increment 1 ;; increment 1
theorem bumpOk {i d : Nat} (h : K i ≤ d) (g : Bits) (r : Bank) :
    Good d bump (g::evenKey i::r) (g::evenKey (i+1)::r) := by
  rw [evenKey,evenKey,Nat.mul_succ]
  exact (incrementOk (Nat.le_of_succ_le h) [g] r).next (incrementOk h [g] r)

def signal (x : Aux) (t : Bits) := x.pos :: packetWord (keyA x) t
def stream : Signals → Bits → Bits
  | [],t => t
  | x::xs,t => signal x (stream xs t)
def short (d : Nat) (x : Aux) := (keyA x).length ≤ d
def small (d : Nat) (xs : Signals) := Every (short d) xs

theorem outputShort {i d : Nat} (h : K i ≤ d) : short d (aux i) := evenShort h
#print axioms bumpOk
#print axioms outputShort
end SatReview.Gen.Hist.VM.Grove
