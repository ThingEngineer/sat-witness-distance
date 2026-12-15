import AffineFormat
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
theorem readRun (x : Bits) :
    Runs readCode (x::zeros 8) (readTime x.length)
      (sliceStart (source x) (randomBlock x) (leading x) (zeros 3)).data := by
  let j := leading x
  let r := zeros 5
  let b := randomBlock x
  have a := readLevel x 0 r
  have f := readFrame (tailBody x) [] ([]::tally j::r)
  have g := restoreFrame (payload x).snd (payload x).fst [] (tally j::r)
  have v := restoreMarks (payload x).snd b j 0 r
  have w := restoreLevel (source x) b j 0 r
  have l := leadingLe x
  have e := Nat.succ_le_succ (Nat.mul_le_mul_left 2 l)
  have h := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (tailShort x)) 2
  have t := Nat.succ_le_succ (Nat.mul_le_mul_left 2 (readBounds x).right.right.left)
  have u := Nat.succ_le_succ (Nat.mul_le_mul_left 3 l)
  exact ((((a.join f).join g).join v).join w).weaken
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e h) t) u) e)

def request {n : Nat} (g : CNF n) (j : Nat) (a : Bits) :=
  unary j (frame a (unary (n-j) (body g [])))

theorem prependUnary (j n : Nat) (t : Bits) :
    prependMarks j (unary n t) = unary (j+n) t := by
  induction j generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih =>
    rw [prependMarks,Nat.succ_add]
    exact ih (n+1)

theorem reconstructCount {j n : Nat} (h : j ≤ n) : j+(n-j) = n := by
  cases Nat.le.dest h with
  | intro t eq =>
    rw [← eq]
    have d (i : Nat) : i+t-i = t := by
      induction i with
      | zero => rw [Nat.zero_add]; rfl
      | succ j ih => rw [Nat.succ_add,Nat.succ_sub_succ]; exact ih
    rw [d]

theorem parseRequest {n : Nat} (g : CNF n) (j : Nat) (a : Bits) (h : j ≤ n) :
    leading (request g j a) = j ∧ source (request g j a) = putCNF g [] ∧
      randomBlock (request g j a) = a := by
  have l : leading (request g j a) = j := leadingUnary _ _
  have e : payload (request g j a) = (rev a [],unary (n-j) (body g [])) := by
    rw [payload,request,stripUnary,unframeLaw]
  refine ⟨l,?_,?_⟩
  · rw [source,l,e]
    dsimp only
    rw [prependUnary,reconstructCount h]
    rfl
  · rw [randomBlock,e]
    exact undo a
#print axioms readRun
#print axioms prependUnary
#print axioms reconstructCount
#print axioms parseRequest
end SatReview.Gen.Hist.VM.Aff
