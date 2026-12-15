import AffinePhysical
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def inputAt (k : Nat) (x a b : Bits) (j : Nat) :=
  physical (k+8) generator (sliced 0 x a b j (zeros (k+3)))
def outputAt (k : Nat) (x y b : Bits) (j : Nat) :=
  physical (k+8) generator (sliced generator.length x y b j (zeros (k+3)))

theorem nativeBlock (c : Clock) (k : Nat) (x a b : Bits) (j : Nat) (l : j ≤ leading x)
    (h : a.length ≤ lengthFor x j) (u : b.length ≤ c.bound x.length) :
    ∃ d, d ≤ (physicalClock c k).bound x.length ∧
      Path (compile (k+8) generator) (inputAt k x a b j) d
        (outputAt k x (assembled x a (j+1)) b j) := by
  have r := generatorTimed x a b j (zeros k) l h
  have p := Nat.succ_pos x.length
  have e : PolyAt (x.length+1) (frameCap c k) (c.power+4)
      (frameCap c k * (x.length+1)^(c.power+4)) := Nat.le_refl _
  have v := atPlus (atPlus e (atConst p 2 _)) e
  have m : PolyAt (x.length+1) 903 4 (queryClock.bound x.length) := Nat.le_refl _
  cases routePath (k+8) r (bankPoly c k x a b j l h u) with
  | intro d z => exact ⟨d,Nat.le_trans z.left (atTimes v m),z.right⟩

theorem nativeExact {n : Nat} (g : CNF n) (c : Clock) (k j : Nat) (a b : Bits) (l : j ≤ n)
    (h : a.length ≤ hashBits n (j+1)) (u : b.length ≤ c.bound (putCNF g []).length) :
    let x := putCNF g []
    let code := compile (k+8) generator
    ∃ d, d ≤ (physicalClock c k).bound x.length ∧
      ∀ t z, execute code (d+t) (inputAt k x a b j) z =
        execute code t (outputAt k x (putCNF (encode g (j+1) a) []) b j) (z.drop d) := by
  have i : leading (putCNF g []) = n := by unfold putCNF; rw [leadingUnary]
  have s : a.length ≤ lengthFor (putCNF g []) j := by
    unfold lengthFor
    rw [i,← hashLength]
    exact h
  have w := nativeBlock c k (putCNF g []) a b j (by rw [i]; exact l) s u
  rw [assembledExact] at w
  cases w with
  | intro d z => exact ⟨d,z.left,runPath z.right⟩
#print axioms nativeBlock
#print axioms nativeExact
end SatReview.Gen.Hist.VM.Aff
