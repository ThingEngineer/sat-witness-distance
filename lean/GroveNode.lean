import GroveWrite
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def keyA (x : Aux) := evenKey x.id
def shape (b : Bool) : Aux := ⟨0,b⟩
def maj (p q : Bool) :=
  writer 2 3 4 1 (header (.maj (shape p) (shape q) root 0 false))
def raw (p q b : Bool) :=
  writer 2 3 4 4 (header (.raw (shape p) (shape q) (shape b)))

def node (g : Bits) (i : Nat) (x y : Aux) (r : Bank) :=
  g::evenKey i::keyA x::keyA y::[]::r

theorem majOk {d i : Nat} (x y : Aux) (g : Bits) (r : Bank)
    (hx : (keyA x).length ≤ d) (hy : (keyA y).length ≤ d) (hi : K i ≤ d) :
    Good d (maj x.pos y.pos) (node g i x y r)
      (node (pushGate (.maj x y root i false) g) i x y r) :=
  writerOk (i:=2) (j:=3) (k:=4) (l:=1) (r:=evenKey i::keyA x::keyA y::[]::r)
    (.maj x y root i false) g ⟨hx,hy,Nat.zero_le _,evenShort hi⟩
    ⟨[evenKey i],keyA y::[]::r,rfl,rfl⟩
    ⟨[evenKey i,keyA x],[]::r,rfl,rfl⟩
    ⟨[evenKey i,keyA x,keyA y],r,rfl,rfl⟩
    ⟨[],keyA x::keyA y::[]::r,rfl,rfl⟩

theorem rawOk {d : Nat} (i : Nat) (x y : Aux) (b : Bool) (g : Bits) (r : Bank)
    (hx : (keyA x).length ≤ d) (hy : (keyA y).length ≤ d) :
    Good d (raw x.pos y.pos b) (node g i x y r)
      (node (pushGate (.raw x y (shape b)) g) i x y r) :=
  writerOk (i:=2) (j:=3) (k:=4) (l:=4) (r:=evenKey i::keyA x::keyA y::[]::r)
    (.raw x y (shape b)) g ⟨hx,hy,Nat.zero_le _,Nat.zero_le _⟩
    ⟨[evenKey i],keyA y::[]::r,rfl,rfl⟩
    ⟨[evenKey i,keyA x],[]::r,rfl,rfl⟩
    ⟨[evenKey i,keyA x,keyA y],r,rfl,rfl⟩
    ⟨[evenKey i,keyA x,keyA y],r,rfl,rfl⟩
#print axioms majOk
#print axioms rawOk
end SatReview.Gen.Hist.VM.Grove
