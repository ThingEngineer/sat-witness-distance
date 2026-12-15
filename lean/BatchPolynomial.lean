import VoteFromTape
namespace SatReview.Gen.Hist.VM
open Names
open Iso Iso.Budget Walsh
def packetCap (D : Nat) := packetFactor*D^28
def batchCap (p : Chance) (m : Program) (D : Nat) :=
  batchTime (packetCap D) (m.clock.bound (packetCap D)) (sampleSize p D)

theorem stageBound {p : Chance} {base : Input} {x : HistoryState} {D : Nat} (m : Program)
    (l : votingScale p base ≤ D) (h : shrinking p base x) :
    let d := atStage base x
    batchTime (restrictedPacket d).length (queryTape m d) (sampleSize p (stageCap p base)) ≤
      batchCap p m D := by
  have z := fitsScale p base
  have u := liftBoundAt (votePacket z h) l
  have a := Nat.le_trans (Nat.le_succ _) u
  have b := Nat.mul_le_mul_left m.clock.factor
    (Nat.pow_le_pow_of_le_left (Nat.succ_le_succ a) m.clock.power)
  exact batchMono a b (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.le_trans z.stages l)))

variable {f g h : Nat → Nat}

def timesK (k : Nat) (s : Budget f) : Budget (fun n => k*f n+1) :=
  ((fixed k).mul s).add (fixed 1)

def batchPolynomial (s : Budget f) (t : Budget g) (k : Budget h) :
    Budget (fun n => batchTime (f n) (g n) (h n)) :=
  let one := fixed 1
  let two := timesK 2 t
  let prep := (((((one.add (timesK 4 t)).add two).add two).add (timesK 3 s)).add (timesK 2 s))
  let sp := (t.add (s.add (fixed 0))).add two
  let plus := sp.add one
  let save := plus.add (((one.add (timesK 3 sp)).add plus).add plus)
  ((prep.add (two.add save)).mul k).add one

def batches (p : Chance) (m : Program) (D : Budget f) :
    Budget (fun n => batchCap p m (f n)) :=
  let s := (fixed packetFactor).mul (D.power 28)
  let t := (fixed m.clock.factor).mul ((s.add (fixed 1)).power m.clock.power)
  let k := ((fixed 16).mul D).mul (fixed (square (markScale p)))
  batchPolynomial s t k

def allBatches (p : Chance) (m : Program) :=
  let z := maximumScale p
  (((batches p m z).mul z).mul (Budget.size.add (fixed 1))).mul (fixed 16)
#print axioms stageBound
end SatReview.Gen.Hist.VM
