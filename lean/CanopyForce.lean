import CanopySelection
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def pinShape (b c : Bool) :=
  writer 2 4 4 4 (header (.raw (shape b) (shape c) (shape c)))
def forceTop (p : Bool) := pinShape (!p) true ;; pinShape p false

theorem pinOk {d : Nat} (i : Nat) (x : Aux) (b : Bool) (g : Bits) (r : Bank)
    (h : short d x) :
    Good d (writer 2 4 4 4 (header (.raw (shape x.pos) (shape b) (shape b))))
      (node g i x root r)
      (node (pushGate (.raw x (shape b) (shape b)) g) i x root r) :=
  writerOk (i:=2) (j:=4) (k:=4) (l:=4) (r:=evenKey i::keyA x::[]::[]::r)
    (.raw x (shape b) (shape b)) g ⟨h,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    ⟨[evenKey i],[]::[]::r,rfl,rfl⟩
    ⟨[evenKey i,keyA x,[]],r,rfl,rfl⟩
    ⟨[evenKey i,keyA x,[]],r,rfl,rfl⟩
    ⟨[evenKey i,keyA x,[]],r,rfl,rfl⟩

def anchors (x : Aux) : Gates :=
  [.raw (Gen.inv x) root root,.raw x (Gen.inv root) (Gen.inv root)]

theorem forceOk {d : Nat} (i : Nat) (x : Aux) (g : Bits) (r : Bank) (h : short d x) :
    Good d (forceTop x.pos) (node g i x root r)
      (node (tape (anchors x) g) i x root r) :=
  (pinOk i (Gen.inv x) true g r h).next
    (pinOk i x false (pushGate (.raw (Gen.inv x) root root) g) r h)
#print axioms pinOk
#print axioms forceOk
end SatReview.Gen.Hist.VM.Canopy
