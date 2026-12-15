import ForwardFields
namespace SatReview.Gen.Hist.VM.Forward
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def tail (v : Args) (s o : Bits) (r : Bank) :=
  digitsOf v.a::digitsOf v.b::digitsOf v.c::s::digitsOf v.z::
    [v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r
variable {d : Nat} {p q : Forge.Block} {v : Args} {g s o : Bits} {r z : Bank}
theorem zero (q : Forge.Block) (h : Good d p (work v g s o r) z) :
    Good d (branch p q) (work v (false::g) s o r) z :=
  chooseBit [] g (Forward.tail v s o r) false (fun b => if b then q else p) h
theorem one (p : Forge.Block) (h : Good d q (work v g s o r) z) :
    Good d (branch p q) (work v (true::g) s o r) z :=
  chooseBit [] g (Forward.tail v s o r) true (fun b => if b then q else p) h
def tag (b : Bool) := put 4 b
theorem tagOk (d : Nat) (v : Args) (g s o : Bits) (r : Bank) (b : Bool) :
    Good d (tag b) (work v g s o r) (work v g (b::s) o r) :=
  write d [g,digitsOf v.a,digitsOf v.b,digitsOf v.c] s
    (digitsOf v.z::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::o::[]::[]::r) b
def raw := tag false ;; Forward.save
def bridge := tag false ;; tag true ;; Forward.save
def maj := eat 0 ;; eat 0 ;; tag true ;; tag true ;; Forward.save
def stop := wipe 0 ;; put 0 false
def select := branch pass (branch stop (branch raw (branch bridge Forward.maj)))
def instruction (a : Gate) (s : Bits) :=
  match a with
  | .raw _ _ _ => true::fields (args a) (false::s)
  | .bridge _ _ => true::fields (args a) (true::false::s)
  | .maj _ _ _ _ _ => true::fields (args a) (true::true::s)
  | _ => s
def forward : Gates → Bits → Bits
  | [],s => s
  | a::as,s => instruction a (forward as s)
def allowed : Gate → Prop
  | .pin _ | .logic _ _ _ _ => False
  | _ => True
def legal (gs : Gates) := ∀ a, a ∈ gs → allowed a
#print axioms zero
#print axioms one
#print axioms tagOk
end SatReview.Gen.Hist.VM.Forward
