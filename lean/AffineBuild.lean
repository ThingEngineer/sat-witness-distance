import AffineRestore
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def produce := connect (connect declareCode rowsBlock) copySource
def generator := connect produce resetBlock

def prefixTime (s n J N : Nat) :=
  declareCost n J N + loopCost (rowCost n N) J + copyCost s

def runningTime (x : Bits) (j : Nat) :=
  prefixTime x.length (leading x) (j+1) (vars (leading x) (j+1))

def buffer (x a : Bits) (J : Nat) :=
  let n := leading x
  rev (tailBody x) (rowsOut n J a (unaryOut (vars n J) []))

theorem bufferReverse (x a : Bits) (J : Nat) : rev (buffer x a J) [] = assembled x a J := by
  have l (v : Bits) : v++[] = v := by
    induction v with
    | nil => rfl
    | cons b _ ih => exact congrArg (List.cons b) ih
  unfold buffer assembled
  dsimp only
  rw [revTwice,l]

theorem produceRun (x a b : Bits) (j : Nat) (r : Bank) (h : a.length ≤ lengthFor x j) :
    Runs produce (cells x a b j [] 0 0 0 r) (runningTime x j)
      (cells x [] b (j+1) (buffer x a (j+1)) (leading x) 0 0 r) := by
  let n := leading x
  let N := vars n (j+1)
  have l := declareRun x a b j r
  have u := runRows x a b 0 (unaryOut N []) (j+1) N r (Nat.le_refl _)
  have z : a.length ≤ hashBits (leading x) (j+1) := by rw [hashLength]; exact h
  rw [hashSpent _ _ z] at u
  have v := copyRun x b (j+1) (rowsOut n (j+1) a (unaryOut N [])) n r
  exact (Runs.thenRun l u).thenRun v

def actualBound (x a : Bits) (j : Nat) :=
  runningTime x j + resetCost (leading x) (buffer x a (j+1)).length

theorem generatorRun (x a b : Bits) (j : Nat) (r : Bank) (h : a.length ≤ lengthFor x j) :
    Route generator (sliced 0 x a b j ([]::[]::[]::r)) (actualBound x a j)
      (sliced generator.length x (assembled x a (j+1)) b j ([]::[]::[]::r)) := by
  have l := (produceRun x a b j r h).thenRun
    (resetRun x b j (buffer x a (j+1)) (leading x) r)
  rw [bufferReverse] at l
  exact l
#print axioms bufferReverse
#print axioms produceRun
#print axioms generatorRun
end SatReview.Gen.Hist.VM.Aff
