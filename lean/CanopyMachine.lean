import CanopyBudget
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
open Walsh
def charge (L : Nat) := applyBudget (Forge.price code) (allowance L)
def machine (L : Nat) := timedDevice code.code (charge L).clock
def height {n : Nat} (f : CNF n) (L : Nat) := addressBits (dimension n f.length) L
def inputBank {n : Nat} (f : CNF n) (L i : Nat) (g : Bits) (r : Bank) :=
  arena (entry g i (height f L) (putCNF f []::r))

theorem inputRoom {n : Nat} (f : CNF n) (L i : Nat) (g : Bits) (r : Bank) :
    let s := (VM.pack (inputBank f L i g r)).length
    g.length ≤ s ∧ (putCNF f []).length ≤ s := by
  let tail := putCNF f []::r
  let v := markers (height f L) [false]
  let p : Bank := [evenKey i,[],[],[],[],[],[],[],v,[]]
  exact ⟨Nat.le_trans (frameFits g (p++tail)).left (packedTail [[],[],[],[]] _),
    Nat.le_trans (frameFits (putCNF f []) r).left (packedTail (arena (g::p)) tail)⟩

theorem machineOk {n i : Nat} (f : CNF n) (L : Nat) (g : Bits) (h : i ≤ g.length)
    (r : Bank) (coins : Bits) :
    run (machine L) (VM.pack (inputBank f L i g r)) coins =
      (true,VM.pack (arena (result g i (height f L) (putCNF f []::r)))) := by
  let s := (VM.pack (inputBank f L i g r)).length
  have a := inputRoom f L i g r
  have b := funded (Nat.le_trans h a.left) (heightCap f L a.right)
  have p := codeOk b g (putCNF f []::r)
  exact timedDeviceRun p.sound (charge L).clock
    (Nat.le_trans (code.paid.covers (envelope s (period L s))) ((charge L).covers s)) coins
#print axioms inputRoom
#print axioms machineOk
end SatReview.Gen.Hist.VM.Canopy
