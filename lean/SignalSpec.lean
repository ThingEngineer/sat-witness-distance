import SignalGate
namespace SatReview.Gen.Hist.VM.Signal
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def step (e j : Nat) (xs : Signals) :=
  seqB (convert ((rankBus e).getD (j+1) R)) fun x => Gen.done (x::xs)
def logs (e j : Nat) (xs : Signals) : Logged (step e j xs) :=
  seqLog (convertLog _) (fun _ => unitLog _)
def records (e i k : Nat) := (stepsLog (p:=step e) (x:=[]) (logs e) k i).gates
def signals (e i k : Nat) := (conversions (rankBus e) k i).value
def data (xs : Signals) := Splice.buf (xs.map liftA)
def produced (e i k : Nat) (g : Bits) := tape (records e i k) g
theorem cursor (e i k : Nat) : (conversions (rankBus e) k i).next = i+k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
theorem outputStep (e i k : Nat) :
    signals e i (k+1) = aux (i+k)::signals e i k :=
  congrArg (fun j => aux j::signals e i k) (cursor e i k)
theorem grows {e k : Nat} (i : Nat) (l : k < e) :
    records e i (k+1) = records e i k ++ pair (i+k) (k+1) := by
  have a : (rankBus e).getD (k+1) R = plain (k+1) := bitsAt e [] k l
  have b : (steps (step e) [] k i).next = i+k := cursor e i k
  have c : records e i (k+1) = records e i k ++
      [Gate.alloc (liftA (aux (steps (step e) [] k i).next)),
       Gate.bridge ((rankBus e).getD (k+1) R) (aux (steps (step e) [] k i).next)] := rfl
  rw [c,b,a]
  rfl
theorem extend {e k : Nat} (i : Nat) (g : Bits) (l : k < e) :
    produced e i (k+1) g = tape (pair (i+k) (k+1)) (produced e i k g) := by
  rw [produced,grows i l,tapeJoin]
  rfl
#print axioms cursor
#print axioms outputStep
#print axioms grows
#print axioms extend
end SatReview.Gen.Hist.VM.Signal
