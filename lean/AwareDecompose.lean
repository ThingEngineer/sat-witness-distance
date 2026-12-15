import AwareGrid
namespace SatReview.Gen.Hist.VM.Aware
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Knowledge
variable {c i : Nat} {a : Env} {es : Knowledge.Table}
variable (b : Gen.Block) (xs : Signals) (i n : Nat)
theorem first (l : b.width ≤ xs.length) :
    Cascade.records b xs i 0 = Duplex.gates b xs i := by
  have t : Duplex.gates b xs i = (fixedLog ((xs.take b.width).take b.width) b i).gates ++ [] := rfl
  rw [t,Cascade.take b xs l]
  rfl
theorem step (l : b.width ≤ xs.length) :
    let v := Duplex.side b xs i
    let z := Cascade.value b (xs.drop b.width) v.next n
    Cascade.records b xs i (n+1) = Duplex.gates b xs i ++
      (Cascade.records b (xs.drop b.width) v.next n ++ Tensor.grid v.value z.value z.next) := by
  have a : (Duplex.side b xs i).next = (fixedTable ((xs.take b.width).take b.width) b i).next := rfl
  have c : (Duplex.side b xs i).value = (fixedTable ((xs.take b.width).take b.width) b i).value := rfl
  have t : Duplex.gates b xs i = (fixedLog ((xs.take b.width).take b.width) b i).gates ++ [] := rfl
  dsimp only
  rw [a,c,t,Cascade.take b xs l,Tile.emptyRight]
  rfl
#print axioms first
#print axioms step
end SatReview.Gen.Hist.VM.Aware
