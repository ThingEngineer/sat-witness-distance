import TrialStream
namespace SatReview.Gen.Hist.VM
open Names
open Iso
def leading : Bits → Nat
  | true::x => leading x+1
  | _ => 0

theorem leadingLe (x : Bits) : leading x ≤ x.length := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons v t ih =>
    cases v with
    | true => exact Nat.succ_le_succ ih
    | false => exact Nat.zero_le _

theorem leadingUnary (n : Nat) (x : Bits) : leading (unary n x) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

def oneSweep (F : TrialFn) (x : Bits) := sweep F x (leading x+1)
def many (F : TrialFn) (x : Bits) := iterations (oneSweep F x) 16
def proposed (F : TrialFn) (x b : Bits) : Bits :=
  match many F x b with
  | .hit w => w
  | .miss _ => []

def faithfulTrials (q : Chance) (m : Program) (F : TrialFn) :=
  ∀ n (g : CNF n), Width g → ∀ j, j ≤ n →
    Streams (trial q m g (j+1)) (F (putCNF g []) j)

variable {q : Chance} {m : Program} {F : TrialFn} {n : Nat} {g : CNF n}

theorem seriesStream (h : faithfulTrials q m F) (w : Width g) (k : Nat) (l : k ≤ n+1) :
    Streams (series q m g k) (sweep F (putCNF g []) k) := by
  induction k with
  | zero => exact blankStream _
  | succ k ih =>
    exact streamRetry (h n g w k (Nat.le_of_succ_le_succ l)) (ih (Nat.le_of_succ_le l))

theorem allStreams (h : faithfulTrials q m F) (w : Width g) (k : Nat) :
    Streams (repeatRun (series q m g (n+1)) k) (iterations (oneSweep F (putCNF g [])) k) := by
  have e : leading (putCNF g []) = n := leadingUnary n _
  unfold oneSweep
  rw [e]
  induction k with
  | zero => exact blankStream _
  | succ k ih => exact streamRetry (seriesStream h w _ (Nat.le_refl _)) ih

theorem proposeHit (a : faithfulTrials q m F) (w : Width g)
    (b : Bits) (e : b.length = (solveWith q m g).cost) (z : Word n)
    (v : (solveWith q m g).run b = some z) :
    proposed F (putCNF g []) b = serialize n (extend n z) := by
  have l := splitTape (search q m g).cost b (Nat.le_trans (tapeBound q m g) (Nat.le_of_eq e.symm))
  have u : Streams (search q m g) (many F (putCNF g [])) := allStreams a w 16
  have r := u _ l.left (b.drop (search q m g).cost)
  have y : (search q m g).run (b.take (search q m g).cost) = some z := v
  unfold proposed
  rw [l.right,y] at r
  rw [r]
  rfl
#print axioms leadingLe
#print axioms leadingUnary
#print axioms seriesStream
#print axioms allStreams
#print axioms proposeHit
end SatReview.Gen.Hist.VM
