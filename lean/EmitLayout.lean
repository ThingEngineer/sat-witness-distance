import EmitCompiler
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
-- Local registers 0..13 after the four-register Forge arena.
-- Gate tape, three input keys, sign output, fourth key, four polarities,
-- unused, owner output, and two unused registers.
structure Args where
  a : Wire
  b : Wire
  c : Wire
  z : Wire

def args : Gate → Args
  | .alloc x => ⟨x,R,R,R⟩
  | .pin x => ⟨x,R,R,R⟩
  | .raw x y z => ⟨liftA x,liftA y,liftA z,R⟩
  | .bridge x z => ⟨R,x,liftA z,R⟩
  | .logic _ x y i => ⟨x,y,plain i,R⟩
  | .maj x y z i _ => ⟨liftA x,liftA y,liftA z,liftA (aux i)⟩

def digitsOf (w : Wire) := Forge.binary (key w)
structure Fits (v : Args) (d : Nat) : Prop where
  a : (digitsOf v.a).length ≤ d
  b : (digitsOf v.b).length ≤ d
  c : (digitsOf v.c).length ≤ d
  z : (digitsOf v.z).length ≤ d

def work (v : Args) (g s o : Bits) (r : Bank) : Bank :=
  g::digitsOf v.a::digitsOf v.b::digitsOf v.c::s::digitsOf v.z::
    [v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r
def ready (g s o : Bits) (r : Bank) : Bank :=
  g::[]::[]::[]::s::[]::[]::[]::[]::[]::[]::o::[]::[]::r

def polar (v : Args) (g : Bits) := v.a.pos::v.b.pos::v.c.pos::v.z.pos::g
def fields (v : Args) (g : Bits) :=
  packetWord (digitsOf v.a) (packetWord (digitsOf v.b)
    (packetWord (digitsOf v.c) (packetWord (digitsOf v.z) (polar v g))))

theorem readyExact (a e : Bits) (r : Bank) : ready [] a e r = bare a e r := rfl
theorem sameKey (x : Wire) (b : Bool) : digitsOf (flipIf x b) = digitsOf x := by
  cases b <;> rfl
#print axioms readyExact
#print axioms sameKey
end SatReview.Gen.Hist.VM.Emit
