import CanopyRecords
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
open Walsh
def envelope (s p : Nat) := K (s+p+p) + (2*K (s+p)+2)*p

theorem funded {i j s p : Nat} (a : i ≤ s) (b : 2^j ≤ p) :
    Space (envelope s p) j i := by
  have l := Nat.add_le_add a b
  have k := kMono l
  have u := kMono (Nat.add_le_add l b)
  have big : p ≤ envelope s p := by
    have one := Nat.mul_le_mul_right (s+p+p) (by decide : 1 ≤ 2)
    rw [Nat.one_mul] at one
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans one
      (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)))
  have x := Nat.le_trans b big
  exact ⟨x,Nat.le_trans (expLarge j) x,Nat.le_trans u (Nat.le_add_right _ _),
    Nat.le_trans (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 k) _) b)
      (Nat.le_add_left _ _)⟩

def period (L s : Nat) := periodCap (s^8) L
def allowance (L : Nat) : Budget (fun s => envelope s (period L s)) :=
  let p := periodPolynomial (Budget.size.power 8) L
  let two := Budget.fixed 2
  let keyFee {f : Nat → Nat} (a : Budget f) := (two.mul a).add (Budget.fixed 1)
  let a := together Budget.size p
  together (keyFee (together a p)) (((two.mul (keyFee a)).add two).mul p)

theorem heightCap {n s : Nat} (f : CNF n) (L : Nat) (l : (putCNF f []).length ≤ s) :
    2^addressBits (dimension n f.length) L ≤ period L s := by
  have z := Nat.le_trans (inputMinimum f) l
  have u : dimension n f.length ≤ s^8 := powBaseLe z 8
  have v := Nat.mul_le_mul_left 4 (triplesMono (Nat.succ_le_succ u))
  exact Nat.le_trans (periodBound _ _)
    (Nat.mul_le_mul_right 2 (powBaseLe (squareLe v) _))
#print axioms funded
#print axioms heightCap
end SatReview.Gen.Hist.VM.Canopy
