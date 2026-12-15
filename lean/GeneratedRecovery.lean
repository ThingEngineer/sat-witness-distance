import PackedInput
namespace SatReview.Gen.Hist
open Names
variable {x y : Axis} {e L : Nat} {g : CNF (e+1)} {q : Chance}

-- No quantification over answer words is needed in the sizing obligation.
def fitsErrors (q : Chance) (g : CNF (e+1)) (x y : Axis) (L : Nat) :=
  let d := packedInput g x y (square L)
  ∀ t, shrinking q d t → threshold d ≤ t.snd → roomForError (atStage d t) x y

theorem generatedSchedule (a : completeAxis x) (b : completeAxis y)
    (u : 0 < L) (s : markScale q*(72*2)*8 ≤ L) (fit : packedLength x y (square L) ≤ e+1)
    (m : voteMoments x y) (r : fitsErrors q g x y L) :
    PackedSchedule q (packedInput g x y (square L)) (bitsUsed x + bitsUsed y) L := by
  refine ⟨packing g a b (Nat.mul_pos u u) fit,(copyShape x y (square L)).left,u,s,?_,?_⟩
  · intro v w h
    have z := copyMembers (x:=x) (y:=y) (n:=square L) h
    rw [z.left,z.right]
    exact m
  · intro t h l v w f
    have z := copyMembers (x:=x) (y:=y) (n:=square L) f
    rw [z.left,z.right]
    exact r t h l

theorem generatedRecovery (h : Randomized (uniqueOn restricted3) q) :
    ∃ m, uniqueCorrect m q ∧ ∀ e (g : CNF (e+1)) x y L,
      let d := packedInput g x y (square L)
      (∀ b v, votedWitness q m d g b = some v → Sat g v) ∧
      (Width g → completeAxis x → completeAxis y → 0 < L → markScale q*(72*2)*8 ≤ L →
        packedLength x y (square L) ≤ e+1 → voteMoments x y → fitsErrors q g x y L →
        (∀ b : Bits, b.length = coinBudget q m d →
          let t := lastVote q (stageAllowance q m (votingScale q d)) m d b
          t.snd < threshold d ∧ t.fst.length < stageCap q d) ∧
        (Unique g → AtLeast 15 16 (coinBudget q m d)
          (fun b => ∃ v, votedWitness q m d g b = some v))) := by
  cases fromPacked h with
  | intro m hm =>
    refine ⟨m,hm.left,?_⟩
    intro n f a b k d
    have v := hm.right d f
    refine ⟨v.left,?_⟩
    intro w u t l size fit mom err
    exact v.right _ k (generatedSchedule u t l size fit mom err) (packedLegal w fit) rfl
#print axioms generatedSchedule
#print axioms generatedRecovery
end SatReview.Gen.Hist
