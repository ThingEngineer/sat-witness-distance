import LiveQuery
namespace SatReview.Gen.Hist
open Names
variable {p : Chance} {A : Nat} {m : Program} {d : Input} {g : CNF d.n}

def markMass (p : Chance) (d : Input) :=
  ∀ z, (2*(markMean p+1)+1)*2^d.r ≤
    2*markScale p * sumFirst (fun i => bit (marks d z i)) (2^d.r)

def roundsFactor (p : Chance) := 2*markScale p
def stageBits (p : Chance) (A : Nat) (m : Program) (d : Input) := sampleSize p A * queryTape m d

def vote (p : Chance) (A : Nat) (m : Program) (d : Input) (b : Bits) (i : Nat) :=
  stageMark p A (queryTape m d) (coinMarks m d i) (b.take (stageBits p A m d))

def keepVote (p : Chance) (A : Nat) (m : Program) (d : Input) (b : Bits) : Keep :=
  fun _ _ => keeping (2^d.r) (vote p A m d b)

def voted (p : Chance) (A : Nat) (m : Program) (d : Input) (b : Bits) :=
  selectRule (keepVote p A m d b) d (fun _ => false)

def afterVote (p : Chance) (A : Nat) (m : Program) (d : Input) (b : Bits) :=
  let y := voted p A m d b
  update d y.fst y.snd

theorem blockLength {b : Bits} {k : Nat} (h : k ≤ b.length) : (b.take k).length = k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    cases b with
    | nil => exact False.elim (Nat.not_lt_zero _ h)
    | cons a b => exact congrArg Nat.succ (ih (b:=b) (Nat.le_of_succ_le_succ h))

theorem factorTwo (p : Chance) : 2 ≤ roundsFactor p :=
  Nat.mul_le_mul_left 2 (markPos p)

theorem votePace (o : LayoutOK d) (ask : threshold d ≤ d.limit) (pos : 0 < A)
    (h : markMass p d) {b : Bits} (l : stageBits p A m d ≤ b.length) :
    let y := voted p A m d b
    Pace (roundsFactor p) d.r y.fst y.snd d.limit := by
  have u : enoughMarks (markScale p) (markMean p) (queryTape m d) (2^d.r) (coinMarks m d) :=
    fun c _ => h (randomOutput m d c)
  have a : 0 < square (markScale p) := Nat.mul_pos (markPos p) (markPos p)
  have z : 0 < sampleSize p A := Nat.mul_pos (Nat.mul_pos (by decide) pos) a
  have rate := manyEligible u z _ (blockLength l)
  have two : 2 ≤ 2^d.r := powMono o.pos
  have v := speedKeep (e := vote p A m d b) two (factorTwo p) rate
  exact selectedPace (f := keepVote p A m d b) (z := fun _ => false) ask v.left v.right

theorem voteSurvives (l : Legal d g) (o : LayoutOK d) {v : Word (owners d).length}
    (h : Sat (formula d) v) {b : Bits}
    (pace : let y := voted p A m d b
            Pace (roundsFactor p) d.r y.fst y.snd d.limit)
    (safe : vote p A m d b (residueOf d v) = false) :
    Has (formula (afterVote p A m d b)) := by
  let y := voted p A m d b
  have e := (decodedSound l v h).left
  have r : residueOf d v < 2^d.r := Nat.mod_lt _ (powPos _)
  have t := voteKeeps r safe
  have keep : keptOld d.r y.fst (rankOf d v) :=
    Or.inr (gatherKeeps _ 0 _ _ (Nat.zero_le _) (by rw [Nat.zero_add]; exact r) t)
  cases stepOnto pace.step e.left keep with
  | intro j hj =>
    have f : Accept g (asBit (rebuild d.r d.maps (phi d.r y.fst j))) := by
      rw [hj.right]; exact e.right
    exact (hasGood (nextLegal l pace.step) o.axis).mpr ⟨j,hj.left,f⟩
#print axioms blockLength
#print axioms factorTwo
#print axioms votePace
#print axioms voteSurvives
end SatReview.Gen.Hist
