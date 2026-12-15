import KnowledgePrefix
namespace SatReview.Gen.Hist.VM.Knowledge
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {c i j k : Nat} {a : Env} {es fs gs : Table}
def run (xs : Gates) (es : Table) := (Circuit.evaluate xs es []).fst
theorem noBits (xs : Gates) (es : Table) : (Circuit.evaluate xs es []).snd = [] := by
  induction xs generalizing es with
  | nil => rfl
  | cons x _ ih =>
    have h : (Circuit.update es [] x).snd = [] := by cases x <;> rfl
    rw [Circuit.evaluate]
    dsimp only
    rw [h]
    exact ih _
theorem join (xs ys : Gates) (es : Table) :
    Knowledge.run (xs++ys) es = Knowledge.run ys (Knowledge.run xs es) := by
  rw [Knowledge.run,Circuit.append,noBits]
  rfl
theorem majority (x y z : Aux) (b : Bool) (h : c ≤ i)
    (hx : Known a es x.id) (hy : Known a es y.id) (hz : Known a es z.id)
    (v : correct a [.maj x y z i b]) :
    Span a c i (i+1) es (Knowledge.run [.maj x y z i b] es) := by
  have u := (majorityTruth a x y z b i).mp (single v)
  rw [auxRead,← Knowledge.read x hx,← Knowledge.read y hy,← Knowledge.read z hz] at u
  have e : Knowledge.run [.maj x y z i b] es = assign a es i :=
    congrArg (fun t => Circuit.write (keyAt i) t es) u.symm
  rw [e]
  exact Knowledge.next _ _ h

#print axioms noBits
#print axioms join
#print axioms majority
end SatReview.Gen.Hist.VM.Knowledge
