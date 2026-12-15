import SelfReduceInvariant
namespace SatReview.Gen.Hist.VM.SelfReduce
open Names Iso
variable {n : Nat}
theorem done {g : CNF n} {s : Node} (l : Live g 0 s) : valid g s = true := by
  cases l.history with
  | intro f v =>
    cases v.right.right.left with
    | intro w h =>
      have z := v.right.right.right _ h
      apply onlyDeclared g _ _ _ z.left
      intro i lt
      have e := z.right i (by rw [Nat.zero_add]; exact lt)
      rw [Nat.zero_add] at e
      exact e.symm

def word (n : Nat) (x : Bits) : Word n := restrict n (readBit x)

theorem selfDist (a : Nat → Bool) (j : Nat) : dist a a j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [dist,ih]
    cases a j <;> rfl

theorem near (g : CNF n) (x : Bits) (h : eval (readBit x) g = true) :
    Close Half g (word n x) := by
  refine ⟨word n x,(finiteSat g _).mpr h,?_⟩
  rw [Half,ham,selfDist]
  exact Nat.zero_le _

theorem outputClose (m : Program) (g : CNF n) (b : Bits)
    (h : eval (readBit (run m (putCNF g []) b).snd) g = true) :
    Close Half g (output m (putCNF g []) b n) := near g _ h
#print axioms done
#print axioms selfDist
#print axioms near
#print axioms outputClose
end SatReview.Gen.Hist.VM.SelfReduce
