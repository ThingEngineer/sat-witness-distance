import MaskTransform
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
def capture (b : Bool) := fetch 5 2 ;; spill 2 13 ;; put 13 b ;; wipe 2 ;; eat 7 ;; eat 7 ;; put 11 true

theorem captureOk {d : Nat} (i : Nat) (x : Aux) (g t m v : Bits) (r : Bank)
    (hx : short d x) :
    Good d (capture x.pos) (g::evenKey i::[]::[]::[]::packetWord (keyA x) []::[]::[true,false]::[]::[]::t::m::[]::v::r) (g::evenKey i::[]::[]::[]::[]::[]::[]::[]::[]::t::(true::m)::[]::(x.pos::packetWord (keyA x) (v))::r) := by
  have h0 := fetchAt (i:=5) (j:=2) (F:=fun U V => g::evenKey i::V::[]::[]::U::[]::[true,false]::[]::[]::t::m::[]::v::r)
    ⟨fun V => ⟨[g,evenKey i,V,[],[]],[]::[true,false]::[]::[]::t::m::[]::v::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,evenKey i],[]::[]::U::[]::[true,false]::[]::[]::t::m::[]::v::r,rfl,fun _ => rfl⟩⟩ (keyA x) ([]) (hx)
  have h1 := saveAt (i:=2) (j:=13) (F:=fun U V => g::evenKey i::U::[]::[]::[]::[]::[true,false]::[]::[]::t::m::[]::V::r)
    ⟨fun V => ⟨[g,evenKey i],[]::[]::[]::[]::[true,false]::[]::[]::t::m::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,evenKey i,U,[],[],[],[],[true,false],[],[],t,m,[]],r,rfl,fun _ => rfl⟩⟩ (keyA x) (v) (hx)
  have h2 := write d [g,evenKey i,keyA x,[],[],[],[],[true,false],[],[],t,m,[]] (packetWord (keyA x) (v)) (r) x.pos
  have h3 := clearAt [g,evenKey i] (keyA x) ([]::[]::[]::[]::[true,false]::[]::[]::t::m::[]::(x.pos::packetWord (keyA x) (v))::r) (hx)
  have h4 := dropBit d [g,evenKey i,[],[],[],[],[]] ([false]) ([]::[]::t::m::[]::(x.pos::packetWord (keyA x) (v))::r) true
  have h5 := dropBit d [g,evenKey i,[],[],[],[],[]] ([]) ([]::[]::t::m::[]::(x.pos::packetWord (keyA x) (v))::r) false
  have h6 := write d [g,evenKey i,[],[],[],[],[],[],[],[],t] (m) ([]::(x.pos::packetWord (keyA x) (v))::r) true
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6))))))

def collect := Forge.fork 5 capture
def restAt (g : Bits) (i : Nat) (t : Bits) (j : Nat) (v : Bits) (r : Bank) :=
  Canopy.clean g i (t::markers j [false]::[]::v::r)
theorem collectOk {d : Nat} (i : Nat) (x : Aux) (g t : Bits) (j : Nat) (v : Bits)
    (r : Bank) (hx : short d x) :
    Good d collect (Grove.stage g i [x] ++ ([]::t::markers j [false]::[]::v::r))
      (restAt g i t (j+1) (signal x v) r) :=
  chooseBit [g,evenKey i,[],[],[]] (packetWord (keyA x) [])
    ([]::[true,false]::[]::[]::t::markers j [false]::[]::v::r) x.pos
    capture (captureOk i x g t _ v r hx)
#print axioms captureOk
#print axioms collectOk
end SatReview.Gen.Hist.VM.Mask
