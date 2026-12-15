import ForgeSame
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def Walk (d i : Nat) (p : Block) (k : Nat) (x y : Bank) :=
  Route (repeatCode i p.code) ⟨0,arena x⟩ ((1+p.bill d+1)*k) ⟨0,arena y⟩

variable {d i k m : Nat} {p : Block} {x y z : Bank}
theorem Walk.nil (d i : Nat) (p : Block) (x : Bank) : Walk d i p 0 x x := Route.stay _

theorem Walk.append (a : Walk d i p k x y) (b : Walk d i p m y z) :
    Walk d i p (k+m) x z := by
  unfold Walk
  rw [Nat.mul_add]
  exact a.join b

theorem Walk.exit (x : Bank) (a : Bits) (r : Bank)
    (f : Walk d x.length p k y (x++((false::a)::r))) (l : k ≤ d) :
    Good d (each x.length p) y (x++(a::r)) :=
  finish (k:=k) (f.join (done d p x a r)) l

theorem once (x : Bank) (a : Bits) (r : Bank)
    (f : Good d p (x++(a::r)) y) :
    Walk d x.length p 1 (x++((true::a)::r)) y := by
  have l := placed (repeatCode x.length p.code)
  unfold repeatCode at l
  dsimp only at l
  have w := placedParts (placedParts l).right
  have v := w.right
  rw [mapLen] at v
  let j := 1+p.code.length+1
  have h := Step.take (arena x) (true::a) r
    (show At (repeatCode x.length p.code) 0 (.take (arena x).length j j 1) from rfl)
  have b := Step.take [] [] ([]::[]::[]::y) (v 0 _ rfl)
  unfold Walk
  rw [Nat.mul_one]
  exact ((Route.one h).join (f.sound.atPC (p:=1) w.left)).join (Route.one b)
#print axioms Walk.nil
#print axioms Walk.append
#print axioms Walk.exit
#print axioms once
end SatReview.Gen.Hist.VM.Forge
