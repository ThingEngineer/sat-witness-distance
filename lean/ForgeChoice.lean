import ForgeIterate
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def split (i : Nat) (B : Bool → Block) : Listing :=
  let p := 1+(B false).code.length+1
  let q := p+(B true).code.length
  [Ins.take (i+4) 1 1 p] ++ ((B false).code.map (relocate 1) ++
    ([Ins.take 0 q q q] ++ (B true).code.map (relocate p)))
def fork (i : Nat) (B : Bool → Block) : Block :=
  ⟨split i B,_,together (together (Budget.fixed 1)
    (together (B false).paid (B true).paid)) (Budget.fixed 1)⟩

theorem chooseBit (x : Bank) (a : Bits) (r : Bank) (b : Bool) (B : Bool → Block)
    {d : Nat} {z : Bank} (f : Good d (B b) (x++(a::r)) z) :
    Good d (fork x.length B) (x++((b::a)::r)) z := by
  let p := 1+(B false).code.length+1
  let q := p+(B true).code.length
  have l := placed (split x.length B)
  unfold split at l
  dsimp only at l
  have u := placedParts (placedParts l).right
  have v := placedParts u.right
  have w := v.left
  have t := v.right
  rw [mapLen] at w t
  have h := Step.take (arena x) (b::a) r
    (show At (split x.length B) 0 (.take (arena x).length 1 1 p) from rfl)
  have e : (split x.length B).length = q := by
    unfold split
    dsimp only
    rw [lenCat,lenCat,lenCat,mapLen,mapLen]
    have j (a b : Nat) : 1+(a+(1+b)) = 1+a+1+b := by rw [← Nat.add_assoc 1,← Nat.add_assoc]
    exact j _ _
  constructor
  show Route (split x.length B) ⟨0,arena (x++((b::a)::r))⟩ (1+((B false).bill d+(B true).bill d)+1)
    ⟨(split x.length B).length,arena z⟩
  rw [e]
  cases b with
  | false =>
    have j := Step.take [] [] ([]::[]::[]::z) (w 0 _ rfl)
    exact ((Route.one h).join ((f.sound.grow (Nat.le_add_right _ _)).atPC
      (p:=1) u.left)).join (Route.one j)
  | true =>
    exact ((Route.one h).join ((f.sound.grow (Nat.le_add_left _ _)).atPC
      (p:=p) t)).weaken (Nat.le_succ _)
#print axioms chooseBit
end SatReview.Gen.Hist.VM.Forge
