import RebuildReturnB
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def bypassP : Piece := ⟨Bypass.block.code,Bypass.costB.clock⟩
def passed (a : Flow.Data) (g : Bits) (r : Bank) := Bypass.output (request a) (Cross.after a g) (stash a r)
def cleanup := Flow.join Clear (Flow.join ReturnA ReturnB)

def home (g i z o x m j : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[]::[]::j::[]::[]::g::i::z::o::[]::[]::[]::x::m::
  []::[]::[]::[]::[]::[]::[]::[]::[]::r

theorem cleanOk (g i c z o x t b w m j : Bits) (r : Bank) :
    Executes cleanup (ClearInput g i c z o x t b w m j r) (home g i z o x m j r) :=
  Flow.link (ClearOk g i c z o x t b w m j r)
    (Flow.link (ReturnAOk g i z o x m j r) (ReturnBOk g i z o x m j r))

variable {n L : Nat} {a : Flow.Data} {g : Bits} {f : CNF n}
theorem passOk (h : Cross.Legal a g f L) (r : Bank) :
    Executes bypassP (inlet a g r) (passed a g r) := by
  let d := Flow.mass (inlet a g r)
  have t := Bypass.chain (Bypass.sufficient (framed h) (stash a r)) (Cross.after a g) (stash a r)
  exact t.sound.grow (Nat.le_trans (Bypass.block.paid.covers (Bypass.capacityB d))
    (Bypass.costB.covers d))
#print axioms cleanOk
#print axioms passOk
end SatReview.Gen.Hist.VM.Rebuild
