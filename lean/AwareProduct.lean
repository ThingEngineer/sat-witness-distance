import SoloProgram
namespace SatReview.Gen.Hist.VM.Aware
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Knowledge
variable {c i : Nat} {a : Env} {es : Knowledge.Table}
theorem product (x y : Aux) (p : c ≤ i) (hx : Known a es x.id) (hy : Known a es y.id)
    (z : Known a es 0) (v : correct a (timesLog x y i).gates) :
    Span a c i (i+4) es (Knowledge.run (timesLog x y i).gates es) := by
  let g : Gates := [.maj x y (inv Gen.root) i false]
  let h : Gates := [.maj x (inv y) Gen.root (i+1) false]
  let j : Gates := [.maj (inv x) y Gen.root (i+2) false]
  let k : Gates := [.maj (aux i) (aux (i+1)) (aux (i+2)) (i+3) false]
  have eq : (timesLog x y i).gates = g++(h++(j++k)) := rfl
  rw [eq] at v
  have t := (Knowledge.split _ g _).mp v
  have u := (Knowledge.split _ h _).mp t.right
  have w := (Knowledge.split _ j _).mp u.right
  have r := Knowledge.majority x y (inv Gen.root) false p hx hy z t.left
  have s := Knowledge.majority x (inv y) Gen.root false (Nat.le_succ_of_le p)
    (r.ext.keep _ hx) (r.ext.keep _ hy) (r.ext.keep _ z) u.left
  have e := r.join s
  have f := Knowledge.majority (inv x) y Gen.root false (Nat.le_succ_of_le (Nat.le_succ_of_le p))
    (e.ext.keep _ hx) (e.ext.keep _ hy) (e.ext.keep _ z) w.left
  have l := e.join f
  have last := Knowledge.majority (aux i) (aux (i+1)) (aux (i+2)) false
    (Nat.le_trans p (Nat.le_add_right i 3))
    (l.covers i (Nat.le_refl _) (Nat.le_add_right _ 2))
    (l.covers (i+1) (Nat.le_succ _) (Nat.le_succ _))
    (l.covers (i+2) (Nat.le_add_right _ _) (Nat.le_refl _)) w.right
  rw [eq,Knowledge.join,Knowledge.join,Knowledge.join]
  exact l.join last
#print axioms product
end SatReview.Gen.Hist.VM.Aware
