import PairAverage
namespace SatReview.Gen.Hist
open Names
variable {X : Type} {μ : CountSpace X} {n H : Nat} {w : Nat → X → Nat} {f : (Nat → X) → Nat}

def middleBit (a : Nat) := bit (decide (a = 1))

def pieceGap (μ : CountSpace X) (n H : Nat) (f : (Nat → X) → Nat) :=
  ∀ i, i < n → ∀ G : X → Nat → X, sliceAt i G →
    cardinal μ * μ.total (fun x => middleBit (f (G x))) ≤
      H * μ.total (fun x => μ.total (fun y => delta (f (G x)) (f (G y))))

theorem pairDelta (μ : CountSpace X) (g : X → Nat) :
    (pairSpaceOf μ).total (fun a => delta (g a.fst.fst) (g a.fst.snd)) =
    2 * μ.total (fun x => μ.total (fun y => delta (g x) (g y))) := by
  rw [← totalScale]
  apply totalEq μ
  intro x
  rw [← totalScale]
  apply totalEq μ
  intro y
  exact (twiceN _).symm

theorem sliceGap (o : monotoneBlocks n w f) (p : pieceGap μ n H f)
    (i : Nat) (l : i < n) (F : DrawPair X → Nat → DrawPair X) (h : sliceAt i F) :
    (pairSpaceOf μ).total (fun a => middleBit (withPrimary f (F a))) ≤
    (pairSpaceOf μ).total (fun a => H*changes (withPrimary f) turnDraw i (F a)) := by
  let G := fun x => primary (F (diagonal x))
  let g := fun x => f (G x)
  have v := pairProjection o l h
  have r := Nat.mul_le_mul_left 2 (p i l G v.left)
  rw [← Rank.reassoc,rotateProduct 2 H] at r
  have a := totalEq (pairSpaceOf μ) (fun a => middleBit (withPrimary f (F a)))
    (fun a => middleBit (g a.fst.fst)) (fun a => congrArg middleBit (v.right a).left)
  have z := totalEq (pairSpaceOf μ) (fun a => H*changes (withPrimary f) turnDraw i (F a))
    (fun a => H*delta (g a.fst.fst) (g a.fst.snd)) (by
      intro a
      dsimp only [changes]
      rw [(v.right a).left,(v.right a).right])
  rw [a,z,totalScale,pairDelta,pairAverage μ (fun x => middleBit (g x))]
  exact r

theorem sliceMoves (s : swappable μ) (o : monotoneBlocks n w f)
    (p : pieceGap μ n H f) (b : X) (i : Nat) (l : i < n) :
    let T := repeatCount (pairSpaceOf μ) (diagonal b) n
    T.total (fun a => middleBit (withPrimary f a)) ≤
      H*T.total (changes (withPrimary f) turnDraw i) := by
  dsimp only
  rw [← totalScale]
  exact sliceBound (productSwap (productSwap s s) boolSwap) _ _ _ l _ _ (sliceGap o p i l)
#print axioms pairDelta
#print axioms sliceGap
#print axioms sliceMoves
end SatReview.Gen.Hist
