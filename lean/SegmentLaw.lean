import SliceRuntime
namespace SatReview.Gen.Hist.VM
open Names
open Iso
abbrev RecoveryFn := Bits → Nat → Bits → Bits → Reply

def splitTrial (A : RecoveryFn) : TrialFn :=
  fun x j b => A x j (b.take (lengthFor x j)) (b.drop (lengthFor x j))

def Recovers (q : Chance) (m : Program) (A : RecoveryFn) :=
  ∀ n (g : CNF n), Width g → ∀ j, j ≤ n → ∀ a : Bits, a.length = hashBits n (j+1) →
    ∀ b : Bits, b.length = freshBits q m g (j+1) → ∀ z,
    A (putCNF g []) j a (b++z) = asReply z (recoverOn q m g (j+1) a b)

theorem cutCat (a b : Bits) :
    (a++b).take a.length = a ∧ (a++b).drop a.length = b := by
  induction a with
  | nil => exact ⟨rfl,rfl⟩
  | cons v a ih => exact ⟨congrArg (List.cons v) ih.left,ih.right⟩

theorem dropAtMost (b : Bits) (n : Nat) : (b.drop n).length ≤ b.length := by
  induction n generalizing b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases b with
    | nil => exact Nat.le_refl _
    | cons _ t => exact Nat.le_trans (ih t) (Nat.le_succ _)

theorem splitStream {q : Chance} {m : Program} {A : RecoveryFn} (l : Recovers q m A) :
    faithfulTrials q m (splitTrial A) := by
  intro n g w j h b e z
  let t := hashBits n (j+1)
  have ey : b.length = t + freshBits q m g (j+1) := e
  have u := splitTape t b (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq ey.symm))
  have m' := congrArg List.length u.right
  rw [lenCat,u.left,ey] at m'
  have d : lengthFor (putCNF g []) j = t := by
    unfold lengthFor putCNF
    rw [leadingUnary]
    exact (hashLength _ _).symm
  have cut := cutCat (b.take t) (b.drop t++z)
  rw [u.left,← catLaw,u.right] at cut
  unfold splitTrial
  rw [d,cut.left,cut.right]
  exact l n g w j h _ u.left _ (Rank.cancelEq m') z
#print axioms cutCat
#print axioms dropAtMost
#print axioms splitStream
end SatReview.Gen.Hist.VM
