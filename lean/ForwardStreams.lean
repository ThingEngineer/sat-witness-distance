import ForwardOwners
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def plan := Flow.join Retain (Flow.join machine Restore)
def build := Flow.join plan (Flow.join Complete.emitter Owners)
def output (d : Input) (r : Bank) :=
  streams d (Forward.data d::ownerBits (owners d)::r)
theorem buildOk (d : Input) (f : CNF d.n) (h : d.source = unpack f)
    (b : Gen.Block) (c : Nat) (e : d.axes = Panels.pairs b c) (r : Bank) :
    Executes build (Emit.start (Emit.encode (gatesFor d) (record d).value) ([]::[]::r))
      (Forward.output d r) := by
  let g := Emit.encode (gatesFor d) (record d).value
  let s := Forward.data d
  let o := ownerBits (spares (record d).value)
  have t : Executes plan (Emit.start g ([]::[]::r)) (Emit.start g (s::[]::r)) :=
    Flow.link (RetainOk g ([]::r)) (Flow.link (extractOk d f h b c e (g::[]::r))
      (RestoreOk s o g ([]::r)))
  have z : Executes Complete.emitter (Emit.start g (s::[]::r)) (streams d (s::[]::r)) :=
    compiled d _
  exact Flow.link t (Flow.link z (OwnersOk (Forge.signs (record d).rows) (ownerBits (owners d)) s r))
def generator (q : Chance) (m : Program) := Flow.join (Complete.writer q m) build
def pad (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
variable {e : Nat}
theorem generated (g : CNF (e+1)) (q : Chance) (m : Program) (v : HistoryState)
    (h : Legal (Replay.params g q v) g) (sh : shrinking q (instanceAt q g) v)
    (l : fitsAddress q g) (r : Bank) :
    Executes (generator q m) (Survey.init g v r) (Forward.output (Replay.params g q v) (pad r)) :=
  Flow.link (Complete.records g q m v h sh l r)
    (buildOk (Replay.params g q v) g h.src (Columns.tableAt (Walsh.dimension (e+1) g.length))
      (Tabulator.copies q) rfl (pad r))
#print axioms buildOk
#print axioms generated
end SatReview.Gen.Hist.VM.Forward
