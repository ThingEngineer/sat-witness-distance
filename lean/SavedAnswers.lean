import BatchRuntime
namespace SatReview.Gen.Hist.VM
open Names
def unframe : Bits → Bits → Bits × Bits
  | true::b::t,z => unframe t (b::z)
  | false::t,z => (z,t)
  | _,z => (z,[])

theorem unframeLaw (x w z : Bits) : unframe (frame x w) z = (rev x z,w) := by
  induction x generalizing z with
  | nil => rfl
  | cons _ _ ih => exact ih _

def countFrames (f : Bits → Bool) : Nat → Bits → Nat
  | 0,_ => 0
  | j+1,w => let z := unframe w []
             countFrames f j z.snd + bit (f z.fst)

theorem popFrame (f : Bits → Bool) (j : Nat) (x w : Bits) :
    countFrames f (j+1) (frame (rev x []) w) = countFrames f j w + bit (f x) := by
  rw [countFrames,unframeLaw,undo]

def fromSaved (d : Input) (i : Nat) (x : Bits) :=
  marks d (fun a => readBit x a.val) i

theorem countSaved (d : Input) (i : Nat) (m : Program) (k j : Nat) (b w : Bits) :
    let n := queryTape m d
    countFrames (fromSaved d i) (k+j) (recorded m.code (restrictedPacket d) n k b w) =
      countFrames (fromSaved d i) j w + markCount n (coinMarks m d i) k b := by
  induction k generalizing b w j with
  | zero =>
    dsimp only
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    dsimp only
    rw [Nat.succ_add,← Nat.add_succ,recorded,ih (j+1),recordAnswer,popFrame,markCount,
      Nat.add_assoc,Nat.add_comm (bit _)]
    rfl

theorem prefixSlices (n k : Nat) (b a : Bits) (e : k*n = b.length) (f : Bits → Bool) :
    markCount n f k (b++a) = markCount n f k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm (k*n)] at e
    have v := splitTape n b (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e))
    have z := cutCat (b.take n) (b.drop n++a)
    rw [v.left,← catLaw,v.right] at z
    have u := congrArg List.length v.right
    rw [lenCat,v.left,← e] at u
    rw [markCount,markCount,z.left,z.right,ih _ (Rank.cancelEq u.symm)]
#print axioms unframeLaw
#print axioms popFrame
#print axioms countSaved
#print axioms prefixSlices
end SatReview.Gen.Hist.VM
