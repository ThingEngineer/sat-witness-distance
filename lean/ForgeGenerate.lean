import ForgeOwners
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def produce := rowsCode ;; bucketCode ;; reduceCode
def records (rs : Rows) (xs : Bus) (r : Bank) :=
  beginRows rs xs.length (ownership xs r)

theorem generator {d : Nat} (rs : Rows) (xs : Bus) (e : 0+6*rs.length ≤ xs.length)
    (l : xs.length ≤ d) (v : Gen.room xs ≤ d) (h : (ownerBits xs).length ≤ d)
    (r : Bank) :
    let g := external xs.length rs 0 e ++ allCycles xs
    trueTriples g → g.length ≤ d →
      Good d produce (records rs xs r) (delivered (compactRows (keepLast g)) ([]::[]::[]::r)) := by
  intro g a k
  have p := rowsOk l rs e (ownership xs r)
  have q := bucketsOk xs l v h (back (external xs.length rs 0 e) [false]) r
  have z := reduceOk l g a k ([]::[]::[]::r)
  have u : back g [false] = back (allCycles xs) (back (external xs.length rs 0 e) [false]) :=
    backAppend _ _ _
  rw [u] at z
  exact p.next (q.next z)

def dataFor (x : Input) (r : Bank) := records (record x).rows (owners x) r
def result (x : Input) (r : Bank) := delivered (efficient x) ([]::[]::[]::r)

theorem produceOk {d : Nat} (x : Input) (r : Bank)
    (l : 3*(owners x).length ≤ d) (v : Gen.room (owners x) ≤ d)
    (h : (ownerBits (owners x)).length ≤ d) :
    Good d produce (dataFor x r) (result x r) := by
  have u : (owners x).length ≤ d := by
    have t := Nat.mul_le_mul_right (owners x).length (show 1 ≤ 3 by decide)
    rw [Nat.one_mul] at t
    exact Nat.le_trans t l
  unfold result
  rw [efficientExact]
  exact generator (record x).rows (owners x) (fit _ _) u v h r (physicalTriples x)
    (Nat.le_trans (countClauses x) l)
#print axioms generator
#print axioms produceOk
end SatReview.Gen.Hist.VM.Forge
