import QueryRows
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def emitHeader := connect (loopBlock 1 (push 6 true)) (push 6 false)
def serializeCode := connect emitHeader (connect sendRows (push 6 false))

theorem headerLoop (a : Bits) (h k : Nat) (b y : Bits) (r : Bank) :
    Runs (loopBlock 1 (push 6 true)) (raw a h k b y r) (loopCost 1 h)
      (raw a 0 k b (marksOut h y) r) := by
  induction h generalizing y with
  | zero => exact loopZero _ [a] _
  | succ h ih =>
    rw [loopTick]
    exact loopNext [a] (tally h) _ (pushRun [a,tally h,tally k,b,[],[]] y ([]::r) true)
      ⟨_,_,_,_,_,_,_,_,rfl⟩ (ih (true::y))

theorem headerRun (a : Bits) (h k : Nat) (b : Bits) (r : Bank) :
    Runs emitHeader (raw a h k b [] r) (loopCost 1 h + 1)
      (raw a 0 k b (unaryOut h []) r) :=
  (headerLoop a h k b [] r).thenRun (pushRun [a,[],tally k,b,[],[]] _ ([]::r) false)

def serialTime (s : Nat) := loopCost 1 s + 1 + (3*s+1)
def inlet (a : RowsIn) (b : Bits) (r : Bank) := raw a.data a.positions a.triples b [] r

theorem serializeRun {n : Nat} (g : CNF n) (h : trueTriples g) (b : Bits) (r : Bank) :
    Runs serializeCode (inlet (rowsOf g) b r) (serialTime (putCNF g []).length)
      (raw [] 0 0 b (rev (putCNF g []) []) r) := by
  cases rowsRun g h b (unaryOut n []) r with
  | intro w v =>
    have e : rev (false::w) [] = putCNF g [] := v.right.trans (unaryReverse n [] (body g []))
    have u := (headerRun (stream g) n g.length b r).thenRun
      (v.left.thenRun (pushRun [[],[],[],b,[],[]] w ([]::r) false))
    have z : false::w = rev (putCNF g []) [] := by rw [← e,undo]
    rw [z] at u
    refine u.grow ?_
    rw [putCNF,unarySize]
    have l := Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ (body g []).length)
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.succ_le_succ (Nat.mul_le_mul_left 3 l)))
      (Nat.succ_le_succ (Nat.mul_le_mul_left 3 (Nat.le_add_left _ _)))
#print axioms headerLoop
#print axioms headerRun
#print axioms serializeRun
end SatReview.Gen.Hist.VM.Query
