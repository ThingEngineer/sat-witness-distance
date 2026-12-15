import UnrollStage
namespace SatReview.Gen.Hist.VM.Series
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
structure JobH where
  e : Nat
  i : Nat
  n : Nat
  j : Nat
  x : Bus
  maps : List MapData

def op (a : JobH) (k : Nat) (y : Bus) :=
  Gen.restore (consts a.e) (a.n+1) a.j (a.maps.getD k ⟨0,[]⟩) y
def part (a : JobH) (k : Nat) := steps (op a) a.x k a.i
def eachOp (a : JobH) (j : Nat) (y : Bus) : Logged (op a j y) :=
  Rebuild.mapLog (consts a.e) (a.n+1) a.j (a.maps.getD j ⟨0,[]⟩) y
def logH (a : JobH) (k : Nat) :=
  (stepLog (p:=op a) (x:=a.x) (n:=k)
    (eachOp a) a.i).gates
def traceH (a : JobH) (g : Bits) (k : Nat) := tape (logH a k) g
def item (a : JobH) (k : Nat) : Flow.Data :=
  ⟨a.e,(part a k).next,a.n,(part a k).value,a.maps.getD k ⟨0,[]⟩,a.j⟩
def encoded (a : JobH) (k : Nat) := putList putMap (a.maps.drop k) []
def state (a : JobH) (g f : Bits) (k : Nat) :=
  Rebuild.bank a.e (part a k).next a.n a.j (part a k).value (traceH a g k) [f]

theorem nextTrace (a : JobH) (g : Bits) (k : Nat) :
    traceH a g (k+1) = tape (Rebuild.records (item a k)) (traceH a g k) := by
  have t : logH a (k+1) = logH a k ++ Rebuild.records (item a k) := by
    unfold logH stepLog Rebuild.records item part
    dsimp only [stepsLog,seqLog,appendTrace,eachOp,Nat.add,op]
  rw [traceH,t,tapeJoin]
  rfl

theorem lastLog (a : JobH) :
    logH a a.maps.length =
      (historyLog (consts a.e) (a.n+1) a.j a.maps a.x a.i).gates := rfl
#print axioms nextTrace
#print axioms lastLog
end SatReview.Gen.Hist.VM.Series
