import RestrictCost
namespace SatReview.Gen.Hist.VM.Restrict
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def ready (m : Program) (d : Nat) {n : Nat} (g : CNF n) (b : Bits) (r : Bank) :=
  let L := (putCNF g []).length
  hold n n (SelfReduce.start g) (BoostSAT.calls d L) (BoostSAT.width m L) b r

theorem recovery (m : Program) (d : Nat) {n : Nat} (g : CNF n) (b : Bits) (r : Bank)
    (l : b.length = (BoostSAT.fee m d).clock.bound (putCNF g []).length) :
    let L := (putCNF g []).length
    Executes (searchP m) (ready m d g b r)
      (endBank n (BoostSAT.recover m d g b) (BoostSAT.calls d L) (BoostSAT.width m L)
        (b.drop (n*BoostSAT.stage m d L)) r) := by
  let L := (putCNF g []).length
  have e := declaredBound g []
  have q : n*BoostSAT.stage m d L ≤ b.length := by
    rw [l]
    exact Nat.le_trans (Nat.mul_le_mul_right _ e) ((BoostSAT.fee m d).covers L)
  have p := splitTape _ _ q
  have a := complete m (BoostSAT.calls d L) (BoostSAT.width m L)
    (monotoneClock _ (BoostSAT.capacity e)) _ (SelfReduce.startFits g)
    _ (b.drop (n*BoostSAT.stage m d L)) p.left r
  rw [p.right] at a
  exact a
#print axioms recovery
end SatReview.Gen.Hist.VM.Restrict
