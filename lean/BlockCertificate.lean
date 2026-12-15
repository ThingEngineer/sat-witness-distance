import ScoreBand
namespace SatReview.Gen.Hist
open Names
variable {X : Type} {μ : CountSpace X} {L K H : Nat}

theorem scoreConcentration (s : swappable μ) (m : 0 < cardinal μ) (b : X)
    (w : Nat → X → Nat) (N e : Nat)
    (h : ∀ i, i < square L → spread μ (w i) (e+e) H)
    (size : K*(H*2)*8 ≤ L) (l : 0 < L) :
    K*(repeatCount μ b (square L)).total
      (fun x => middleBit (scoreBand (square L) N e w x)) ≤ cardinal (repeatCount μ b (square L)) :=
  productGap s m b (monotoneScores _ _ _ _) h (thinScores _ _ _ _) size l
    (fun _ => bandTwo _ _ _)

structure BlockCertificate (p : Chance) (d : Input) (z : Word (owners d).length)
    (μ : CountSpace X) (b : X) (L H N : Nat) (w : Nat → X → Nat) : Prop where
  exchange : swappable μ
  nonempty : 0 < cardinal μ
  positive : 0 < L
  size : markScale p*(H*2)*8 ≤ L
  separation : ∀ i, i < square L → spread μ (w i) (errorCap d + errorCap d) H
  volume : cardinal (repeatCount μ b (square L)) = 2^(d.r-1)
  covers : 2^(d.r-1) ≤ extremes errorCap d z +
    (repeatCount μ b (square L)).total
      (fun x => middleBit (scoreBand (square L) N (errorCap d) w x))

theorem countedBand {p : Chance} {d : Input} {z : Word (owners d).length}
    {b : X} {N : Nat} {w : Nat → X → Nat} (a : BlockCertificate p d z μ b L H N w) :
    markScale p * 2^(d.r-1) ≤ 2^(d.r-1) + markScale p * extremes errorCap d z := by
  have h := scoreConcentration a.exchange a.nonempty b w N (errorCap d)
    a.separation a.size a.positive
  rw [a.volume] at h
  have r := Nat.mul_le_mul_left (markScale p) a.covers
  rw [Nat.mul_add,Nat.add_comm (markScale p * extremes _ _ _)] at r
  exact Nat.le_trans r (Nat.add_le_add_right h _)

def blockFamily (p : Chance) (base : Input) :=
  ∀ x, shrinking p base x → threshold base ≤ x.snd →
    ∀ z, ∃ X : Type, ∃ μ : CountSpace X, ∃ b L H N w,
      BlockCertificate p (atStage base x) z μ b L H N w

theorem blocksEnough {p : Chance} {base : Input} (a : blockFamily p base) :
    smallBallFamily p base := by
  intro x r l z
  cases a x r l z with
  | intro X u => cases u with
    | intro measure u => cases u with
      | intro b u => cases u with
        | intro L u => cases u with
          | intro H u => cases u with
            | intro N u => cases u with
              | intro w h => exact countedBand h

theorem fromBlocks {p : Chance} (a : Randomized (uniqueOn restricted3) p) :
    ∃ m, uniqueCorrect m p ∧ ∀ base (g : CNF base.n),
      (∀ b v, votedWitness p m base g b = some v → Sat g v) ∧
      (LayoutOK base → Legal base g → base.maps = [] → blockFamily p base → Unique g →
        AtLeast 15 16 (coinBudget p m base)
          (fun b => ∃ v, votedWitness p m base g b = some v)) := by
  cases massRecovery a with
  | intro m h =>
    refine ⟨m,h.left,?_⟩
    intro base g
    have t := h.right base g
    exact ⟨t.left,fun o l z u => (t.right o l z (enoughMass o (blocksEnough u))).right⟩
#print axioms scoreConcentration
#print axioms countedBand
#print axioms blocksEnough
#print axioms fromBlocks
end SatReview.Gen.Hist
