import PanelsBudget
namespace SatReview.Gen.Hist.VM.Panels
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pad (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
def input (d : Input) (f : CNF d.n) (n c : Nat) (r : Bank) :=
  Panels.start (Columns.tableAt n) (addressBus d) (converted d).next c
    (Signal.afterSignals d f) (putCNF f []) [false] (pad r)
def output (d : Input) (f : CNF d.n) (n c : Nat) (r : Bank) :=
  ended (Columns.tableAt n) (addressBus d) (converted d).next c
    (Signal.afterSignals d f) (putCNF f []) [false] (pad r)
theorem sameDim (n : Nat) : Duplex.dim (Columns.tableAt n) = Roster.ticks n := by
  let k := Walsh.addressWidth n
  exact congrArg Roster.ticks (tabulated (Walsh.codeTable k (Walsh.codes k n)) n k).right.left
theorem align (d : Input) (f : CNF d.n) (n c : Nat) (r : Bank) :
    Addressing.result d f n c r = input d f n c r := by
  rw [input,Panels.start,Duplex.entry,Duplex.tail,sameDim]
  rfl
theorem layout (n : Nat) : Columns.rectangular (Columns.tableAt n) :=
  Columns.rowWidth (Walsh.codeTable _ (Walsh.codes _ n)) n (Walsh.addressWidth n)
theorem encoding (d : Input) (f : CNF d.n) (h : d.source = unpack f)
    (b : Gen.Block) (c : Nat) (w : d.axes = pairs b c) :
    outputBits (Panels.done b (addressBus d) (converted d).next c).value
      (printed b (addressBus d) (converted d).next c (Signal.afterSignals d f)) =
        Emit.encode (gatesFor d) (record d).value := by
  rw [Signal.remaining d f h,Panels.done,printed,← w]
  rfl
#print axioms sameDim
#print axioms align
#print axioms layout
#print axioms encoding
end SatReview.Gen.Hist.VM.Panels
