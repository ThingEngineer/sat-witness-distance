import CanopyUnpack
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def closeBranch (p : Bool) := fetch 5 2 ;; forceTop p ;; release
def closeTop := Forge.fork 5 closeBranch
def clean (g : Bits) (i : Nat) (r : Bank) :=
  station g i [] [] ++ ([]::[]::[]::r)

theorem closeOk {d : Nat} (i : Nat) (x : Aux) (g : Bits) (r : Bank)
    (hx : short d x) :
    Good d closeTop (Grove.stage g i [x] ++ ([]::r))
      (clean (tape (anchors x) g) i r) := by
  have a := access i x g r hx
  have b := forceOk i x g ([]::[]::[true,false]::[]::[]::r) hx
  have c := releaseOk i x (tape (anchors x) g) r hx
  exact chooseBit [g,evenKey i,[],[],[]] (packetWord (keyA x) [])
    ([]::[true,false]::[]::[]::r) x.pos closeBranch (a.next (b.next c))

def code := treePhase ;; closeTop
def prefixGates (j i : Nat) := prior j i ++ anchors (selected j i).value
def result (g : Bits) (i j : Nat) (r : Bank) :=
  clean (tape (prefixGates j i) g) (selected j i).next (saved j i::r)

theorem codeOk {d i j : Nat} (h : Space d j i) (g : Bits) (r : Bank) :
    Good d code (entry g i j r) (result g i j r) := by
  have f := rootInfo true (xs:=(names j i).value) (leafNames j i).len
    (namesShort h.leaves) h.room
  rw [result,prefixGates,tapeJoin]
  exact (phaseOk h g r).next (closeOk (selected j i).next (selected j i).value
    (tape (prior j i) g) (saved j i::r) f.right.left)
#print axioms closeOk
#print axioms codeOk
end SatReview.Gen.Hist.VM.Canopy
