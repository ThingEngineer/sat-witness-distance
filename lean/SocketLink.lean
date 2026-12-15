import SocketOrient
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def deck (g : Bits) (i : Nat) (x y : Aux) (u v m o : Bits) (a : Wire) (r : Bank) :=
  g::valKey i::keyA x::keyA y::[]::u::v::m::o::digitsOf a::r

def bridge (k j : Nat) (p : Bool) := writer 4 k j 4 (header (.bridge (plain 0) (shape p)))
def connectBits (p q : Bool) := bridge 9 2 p ;; simple 1 false true ;; bridge 1 3 q
def triple (a : Wire) (x y : Aux) (i : Nat) : Gates :=
  [.bridge a x,.alloc (plain i),.bridge (plain i) y]

theorem connectOk {d i : Nat} (x y : Aux) (a : Wire)
    (hx : short d x) (hy : short d y) (ha : Trial.Fits d a) (hi : K i ≤ d)
    (g u v m o : Bits) (r : Bank) :
    Good d (connectBits x.pos y.pos) (deck g i x y u v m o a r)
      (deck (tape (triple a x y i) g) i x y u v m o a r) := by
  let z := valKey i::keyA x::keyA y::[]::u::v::m::o::digitsOf a::r
  let w := u::v::m::o::digitsOf a::r
  have start := writerOk (i:=4) (j:=9) (k:=2) (l:=4) (r:=z)
    (.bridge (Start.high a) x) g ⟨Nat.zero_le _,ha.right,hx,Nat.zero_le _⟩
    ⟨[valKey i,keyA x,keyA y],w,rfl,rfl⟩
    ⟨[valKey i,keyA x,keyA y,[],u,v,m,o],r,rfl,rfl⟩
    ⟨[valKey i],keyA y::[]::w,rfl,rfl⟩
    ⟨[valKey i,keyA x,keyA y],w,rfl,rfl⟩
  let s := pushGate (.bridge (Start.high a) x) g
  have alloc := simpleOk (i:=1) (r:=z) (plain i) s false
    ⟨[],keyA x::keyA y::[]::w,rfl,rfl⟩ (keyShort hi)
  have finish := writerOk (i:=4) (j:=1) (k:=3) (l:=4) (r:=z)
    (.bridge (plain i) y) (pushGate (.alloc (plain i)) s)
    ⟨Nat.zero_le _,keyShort hi,hy,Nat.zero_le _⟩
    ⟨[valKey i,keyA x,keyA y],w,rfl,rfl⟩
    ⟨[],keyA x::keyA y::[]::w,rfl,rfl⟩
    ⟨[valKey i,keyA x],[]::w,rfl,rfl⟩
    ⟨[valKey i,keyA x,keyA y],w,rfl,rfl⟩
  have result0 : Good d (connectBits x.pos y.pos) (deck g i x y u v m o a r)
      (deck (tape (triple (Start.high a) x y i) g) i x y u v m o a r) :=
    start.next (alloc.next finish)
  rw [Trial.raise ha] at result0
  exact result0
#print axioms connectOk
end SatReview.Gen.Hist.VM.Socket
