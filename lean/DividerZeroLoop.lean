import DividerPrime
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def seed (e j : Nat) (g i o s m b : Bits) :=
  deskD g i (valKey (e+1)) o (Trial.pack (zeros e j) []) [] [] [] s m b

theorem zeroWalk {e d : Nat} (h : K (e+2) ≤ d)
    (g i o s m b : Bits) (r : Bank) (j : Nat) (v : Bits) :
    Forge.Walk d 20 primeBit j
      (seed e 0 g i o s m b ++ (markers j v::[false]::r))
      (seed e j g i o s m b ++ (v::markers j [false]::r)) := by
  induction j generalizing v with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    rw [← markersSucc]
    exact (ih (true::v)).append (once (seed e j g i o s m b) v (markers j [false]::r)
      (primeBitOk g i (valKey (e+1)) o (Trial.pack (zeros e j) []) s m b
        v (markers j [false]) r (keyShort (Start.earlier h))))

theorem reverseZeros (e j : Nat) : (zeros e j).reverse = zeros e j := by
  have aux (n k : Nat) : List.reverseAux (zeros e n) (zeros e k) = zeros e (n+k) := by
    induction n generalizing k with
    | zero => rw [Nat.zero_add]; rfl
    | succ n ih =>
      rw [Nat.succ_add]
      exact ih (k+1)
  exact aux j 0
#print axioms zeroWalk
#print axioms reverseZeros
end SatReview.Gen.Hist.VM.Divider
