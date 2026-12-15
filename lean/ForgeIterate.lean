import ForgeLoop
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {d i k : Nat} {p : Block} {y z : Bank}
theorem lap (x : Bank) (a : Bits) (r : Bank)
    (f : Good d p (x++(a::r)) y) (g : Laps d x.length p k y z) :
    Laps d x.length p (k+1) (x++((true::a)::r)) z := by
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
  unfold Laps
  rw [Nat.mul_succ,Nat.add_comm (_*k),Nat.add_assoc]
  exact (((Route.one h).join (f.sound.atPC (p:=1) w.left)).join (Route.one b)).join g

theorem finish (a : Laps d i p k y z) (e : k ≤ d) : Good d (each i p) y z :=
  ⟨a.grow (Nat.add_le_add_right (Nat.mul_le_mul_left _ e) 1)⟩
#print axioms lap
#print axioms finish
end SatReview.Gen.Hist.VM.Forge
