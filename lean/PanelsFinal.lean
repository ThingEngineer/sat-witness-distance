import PanelsAlign
namespace SatReview.Gen.Hist.VM.Panels
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {e : Nat}
theorem runPhase (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (r : Bank) :
    let d := Replay.params g q v
    let n := Walsh.dimension (e+1) g.length
    let c := Tabulator.copies q
    Executes (device q m) (Addressing.result d g n c r) (output d g n c r) := by
  let d := Replay.params g q v
  let n := Walsh.dimension (e+1) g.length
  let c := Tabulator.copies q
  let b := Columns.tableAt n
  have l : (addressBus d).length = (b.width+b.width)*c := by
    have t : d.r = (b.width+b.width)*c+1 := Walsh.packedBits g n (Walsh.sideLength q)
    rw [busSize,t]
    rfl
  have a : (putCNF g []).length ≤ Flow.mass (input d g n c r) := by
    apply Flow.field
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))
  have z := Nat.le_trans (Emit.sizeAt d) (Nat.succ_le_succ
    (Nat.mul_le_mul_left 18 (Replay.keySize g q m v sh a)))
  rw [← encoding d g h.src b c rfl] at z
  show Executes (device q m) (Addressing.result d g n c r) (output d g n c r)
  rw [align]
  exact runDevice q m (layout n) (Addressing.positive d) l
    (Addressing.fresh d g h.src (Inspect.prior g q v h).right) z
def machine (q : Chance) (m : Program) := Flow.join (Addressing.machine q m) (device q m)
theorem full (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) :
    Executes (machine q m) (Survey.init g v r)
      (output (Replay.params g q v) g (Walsh.dimension (e+1) g.length) (Tabulator.copies q) r) :=
  Flow.link (Addressing.full g q m v h sh l r) (runPhase g q m v h sh r)
#print axioms runPhase
#print axioms full
end SatReview.Gen.Hist.VM.Panels
