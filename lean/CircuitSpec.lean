import ForwardReached
namespace SatReview.Gen.Hist.VM.Circuit
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
abbrev Entries := Ledger.Entries
def value (es : Entries) (x : Wire) := Ledger.find (digitsOf x) false es
def read (es : Entries) (x : Wire) := Circuit.value es x == x.pos
def write (k : Bits) (v : Bool) (es : Entries) : Entries := (k,v)::es
def force (x y z : Bool) (k : Bits) (es : Entries) :=
  if x || y then es else Circuit.write k z es
def bridge (a : Bool) (b : Bits) := !xor2 a (Ballot.firstBit b)
def update (es : Entries) (b : Bits) : Gate → Entries × Bits
  | .raw x y z => (Circuit.force (Circuit.read es (liftA x)) (Circuit.read es (liftA y))
      z.pos (outKey z) es,b)
  | .bridge _ z => (Circuit.write (outKey z) (Circuit.bridge (Circuit.value es R) b) es,b.drop 1)
  | .maj x y z i _ => (Circuit.write (outKey (aux i))
      (maj (Circuit.read es (liftA x)) (Circuit.read es (liftA y)) (Circuit.read es (liftA z))) es,b)
  | _ => (es,b)
def evaluate : Gates → Entries → Bits → Entries × Bits
  | [],es,b => (es,b)
  | g::gs,es,b =>
    let t := Circuit.update es b g
    evaluate gs t.fst t.snd
def cell (k j : Bits) (es : Entries) (g b u v w : Bits) (r : Bank) : Bank :=
  []::k::j::[]::[]::[]::Ledger.tape es::g::b::u::v::w::r
def desk (es : Entries) (g b : Bits) (r : Bank) :=
  cell [] [] es g b [] [] [] r
def loaded (es : Entries) (a : Args) (g b : Bits) (r : Bank) :=
  cell (digitsOf a.c) (digitsOf a.z) es (polar a g) b
    [Circuit.value es a.a] [Circuit.value es a.b] [Circuit.value es a.c] r
theorem append (gs hs : Gates) (es : Entries) (b : Bits) :
    evaluate (gs++hs) es b =
      evaluate hs (evaluate gs es b).fst (evaluate gs es b).snd := by
  induction gs generalizing es b with
  | nil => rfl
  | cons a _ ih => exact ih (Circuit.update es b a).fst (Circuit.update es b a).snd
#print axioms append
end SatReview.Gen.Hist.VM.Circuit
