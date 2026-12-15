import StartSum
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
theorem chooseEmpty (x : Bank) (r : Bank) (B : Bool → Forge.Block)
    {d : Nat} {z : Bank} (f : Good d (B false) (x++([]::r)) z) :
    Good d (Forge.fork x.length B) (x++([]::r)) z := by
  let p := 1+(B false).code.length+1
  let q := p+(B true).code.length
  have l := placed (Forge.split x.length B)
  unfold Forge.split at l
  dsimp only at l
  have u := placedParts (placedParts l).right
  have v := placedParts u.right
  have w := v.left
  have t := v.right
  rw [mapLen] at w t
  have h := Step.take (arena x) [] r
    (show At (Forge.split x.length B) 0 (.take (arena x).length 1 1 p) from rfl)
  have e : (Forge.split x.length B).length = q := by
    unfold Forge.split
    dsimp only
    rw [lenCat,lenCat,lenCat,mapLen,mapLen]
    have j (a b : Nat) : 1+(a+(1+b)) = 1+a+1+b := by rw [← Nat.add_assoc 1,← Nat.add_assoc]
    exact j _ _
  constructor
  show Route (Forge.split x.length B) ⟨0,arena (x++([]::r))⟩ (1+((B false).bill d+(B true).bill d)+1)
    ⟨(Forge.split x.length B).length,arena z⟩
  rw [e]
  have j := Step.take [] [] ([]::[]::[]::z) (w 0 _ rfl)
  exact ((Route.one h).join ((f.sound.grow (Nat.le_add_right _ _)).atPC
    (p:=1) u.left)).join (Route.one j)

def remaining (v j : Nat) := Forge.binary (v >>> j)

theorem moreDigits (n : Nat) :
    Forge.binary (n+1) = ((n+1)%2 == 1) :: Forge.binary ((n+1)/2) := by
  have l := Nat.le_of_lt_succ (halfSmaller n)
  have h := tidyUnique (cleanDigits l) (cleanDigits (Nat.le_refl ((n+1)/2)))
    ((digitsVal l).trans (binValue _).symm)
  exact congrArg (List.cons _) h

theorem tailSize (v j : Nat) : (remaining v j).length ≤ (Forge.binary v).length := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    apply Nat.le_trans _ ih
    show (Forge.binary ((v >>> j)/2)).length ≤ (Forge.binary (v >>> j)).length
    cases v >>> j with
    | zero => exact Nat.le_refl _
    | succ k => rw [moreDigits k]; exact Nat.le_succ _

theorem pickBit (x : Bank) (r : Bank) (B : Bool → Forge.Block)
    {d : Nat} {z : Bank} (v j : Nat)
    (f : Good d (B (digit v j)) (x++(remaining v (j+1)::r)) z) :
    Good d (Forge.fork x.length B) (x++(remaining v j::r)) z := by
  have u : remaining v (j+1) = Forge.binary ((v >>> j)/2) := rfl
  rw [u,digit] at f
  unfold remaining
  cases e : v >>> j with
  | zero =>
    rw [e] at f
    exact chooseEmpty x r B f
  | succ k =>
    rw [e] at f
    rw [moreDigits]
    exact chooseBit x _ r _ B f
#print axioms chooseEmpty
#print axioms moreDigits
#print axioms tailSize
#print axioms pickBit
end SatReview.Gen.Hist.VM.Start
