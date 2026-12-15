import CascadeDown
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def value (b : Gen.Block) (xs : Signals) (i n : Nat) := axisRun xs (repeated b (n+1)) i
def records (b : Gen.Block) (xs : Signals) (i n : Nat) := (axisLog xs (repeated b (n+1)) i).gates
def print (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) := tape (records b xs i n) g
def rest (b : Gen.Block) (xs : Signals) (n : Nat) := xs.drop (b.width*(n+1))
variable (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits)
theorem take (l : b.width ≤ xs.length) :
    (xs.take b.width).take b.width = xs.take b.width := by
  have a := Columns.takeAll (xs.take b.width)
  rw [(Duplex.len xs b.width l).left] at a
  exact a
theorem first (l : b.width ≤ xs.length) :
    (value b xs i 0).next = (Duplex.side b xs i).next ∧
    (value b xs i 0).value = (Duplex.side b xs i).value ∧ Cascade.print b xs i 0 g = edge b xs i g := by
  have a : (Duplex.side b xs i).next = (fixedTable ((xs.take b.width).take b.width) b i).next := rfl
  have c : (Duplex.side b xs i).value = (fixedTable ((xs.take b.width).take b.width) b i).value := rfl
  have t : Duplex.gates b xs i = (fixedLog ((xs.take b.width).take b.width) b i).gates ++ [] := rfl
  rw [a,c,edge,t,take b xs l]
  exact ⟨rfl,rfl,rfl⟩
theorem step (l : b.width ≤ xs.length) :
    let v := Duplex.side b xs i
    let z := value b (xs.drop b.width) v.next n
    let u := Tensor.patch v.value z.value z.next
    (value b xs i (n+1)).next = u.next ∧ (value b xs i (n+1)).value = u.value ∧
    Cascade.print b xs i (n+1) g =
      Tensor.written v.value z.value z.next (Cascade.print b (xs.drop b.width) v.next n (edge b xs i g)) := by
  have a : (Duplex.side b xs i).next = (fixedTable ((xs.take b.width).take b.width) b i).next := rfl
  have c : (Duplex.side b xs i).value = (fixedTable ((xs.take b.width).take b.width) b i).value := rfl
  have t : Duplex.gates b xs i = (fixedLog ((xs.take b.width).take b.width) b i).gates ++ [] := rfl
  dsimp only
  rw [a,c,edge,t,take b xs l,Tile.emptyRight]
  let v := fixedTable (xs.take b.width) b i
  let z := value b (xs.drop b.width) v.next n
  have e : records b xs i (n+1) = (fixedLog (xs.take b.width) b i).gates ++
      (records b (xs.drop b.width) v.next n ++ Tensor.grid v.value z.value z.next) := rfl
  refine ⟨rfl,rfl,?_⟩
  rw [Cascade.print,e,tapeJoin,tapeJoin]
  rfl
#print axioms take
#print axioms first
#print axioms step
end SatReview.Gen.Hist.VM.Cascade
