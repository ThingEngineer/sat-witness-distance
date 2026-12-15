import BroadRecords
namespace SatReview.Gen.Hist.VM.Broad
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.Forward
variable (d : Input) (f : CNF d.n)
theorem extract (h : d.source = unpack f) (r : Bank) :
    Executes Forward.machine (Emit.start (Emit.encode (gatesFor d) (record d).value) r)
      (Emit.ready [] (Forward.data d) (ownerBits (spares (record d).value)) r) := by
  rw [Forward.split d f h]
  exact Forward.runTape _ (Tensor.allowed d) _ _ _ _
theorem buildOk (h : d.source = unpack f) (r : Bank) :
    Executes Forward.build (Emit.start (Emit.encode (gatesFor d) (record d).value) ([]::[]::r))
      (Forward.output d r) := by
  let g := Emit.encode (gatesFor d) (record d).value
  let s := Forward.data d
  let o := ownerBits (spares (record d).value)
  have t : Executes plan (Emit.start g ([]::[]::r)) (Emit.start g (s::[]::r)) :=
    Flow.link (RetainOk g ([]::r)) (Flow.link (extract d f h (g::[]::r))
      (RestoreOk s o g ([]::r)))
  have z : Executes Complete.emitter (Emit.start g (s::[]::r)) (streams d (s::[]::r)) :=
    compiled d _
  exact Flow.link t (Flow.link z (OwnersOk (Forge.signs (record d).rows) (ownerBits (owners d)) s r))
def generator (L : Nat) (c : Clock) := Flow.join (Broad.writer L c) Forward.build
def saved (r : Bank) := []::[]::[]::[]::[]::Broad.pad r
theorem generated (b : Gen.Block) (n : Nat) (r : Bank) (L : Nat) (c : Clock)
    (h : Legal d f) (v : Series.Valid (Replay.job d) (prefixTape d) f L)
    (a : LayoutOK d) (e : d.axes = TwinAxis.axes b n)
    (l : d.r = (TwinAxis.width b n + TwinAxis.width b n)+1) (w : Columns.rectangular b)
    (t : (ownerBits (owners d)).length ≤ c.bound (VM.pack r).length) :
    Executes (Broad.generator L c) (Broad.entry d f b n r) (Forward.output d (Broad.saved r)) :=
  Flow.link (Broad.records d f b n r L c h v a e l w t) (buildOk d f h.src (Broad.saved r))
#print axioms extract
#print axioms buildOk
#print axioms generated
end SatReview.Gen.Hist.VM.Broad
