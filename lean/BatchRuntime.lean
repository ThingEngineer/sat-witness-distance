import CallRuntime
namespace SatReview.Gen.Hist.VM
open Names
def recorded (ops : Code) (x : Bits) (n : Nat) : Nat → Bits → Bits → Bits
  | 0,_,w => w
  | k+1,b,w => recorded ops x n k (b.drop n) (recordAnswer ops x n (b.take n) w)

def batchTime (s n k : Nat) := callTime s n*k + 1

theorem dropRoom (n j : Nat) (b : Bits) (h : n+j ≤ b.length) : j ≤ (b.drop n).length := by
  have z := splitTape n b (Nat.le_trans (Nat.le_add_right _ _) h)
  have u := congrArg List.length z.right
  rw [lenCat,z.left] at u
  rw [← u] at h
  exact plusCancel h

theorem batchRun (ops : Code) (x b : Bits) (n k : Nat) (w : Bits) (r : Bank)
    (e : k*n ≤ b.length) :
    Route (batchCode ops) (batchState 0 x b n k w r) (batchTime x.length n k)
      (batchState (batchCode ops).length x (b.drop (k*n)) n 0 (recorded ops x n k b w) r) := by
  induction k generalizing b w with
  | zero =>
    rw [Nat.zero_mul,batchLen]
    exact pull5 (bpc0 ops) [] [] [] b (tally n) [] _
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm (k*n)] at e
    have a := callRun ops x b n k w r (Nat.le_trans (Nat.le_add_right _ _) e)
    have v := ih (b.drop n) (recordAnswer ops x n (b.take n) w) (dropRoom n _ b e)
    rw [dropAfter] at v
    rw [batchTime,Nat.mul_succ,Nat.add_comm (callTime x.length n*k),Nat.add_assoc,
      Nat.succ_mul,Nat.add_comm (k*n)]
    exact a.join v

def voteRecords (p : Chance) (A : Nat) (m : Program) (d : Input) (b : Bits) :=
  recorded m.code (restrictedPacket d) (queryTape m d) (sampleSize p A) b []

theorem voteCalls (p : Chance) (A : Nat) (m : Program) (d : Input) (b : Bits) (r : Bank)
    (e : stageBits p A m d ≤ b.length) :
    Route (batchCode m.code)
      (batchState 0 (restrictedPacket d) b (queryTape m d) (sampleSize p A) [] r)
      (batchTime (restrictedPacket d).length (queryTape m d) (sampleSize p A))
      (batchState (batchCode m.code).length (restrictedPacket d) (b.drop (stageBits p A m d))
        (queryTape m d) 0 (voteRecords p A m d b) r) :=
  batchRun _ _ _ _ _ _ _ e
#print axioms dropRoom
#print axioms batchRun
#print axioms voteCalls
end SatReview.Gen.Hist.VM
