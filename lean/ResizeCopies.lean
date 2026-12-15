import ResizeHeader
namespace SatReview.Gen.Hist.VM.Resize
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def copyCode := spill 7 8 ;; fetch 8 0
def copyP : Piece := ⟨copyCode.code,Forge.price copyCode⟩
theorem copyOk (x a : Bits) (r : Bank) :
    Executes copyP (port x a r) (port (a++x) a r) := by
  let w := [x,[],[],[],[],[],[]]
  have h : PairAt 7 8 (fun u v => w++(u::v::r)) :=
    ⟨fun v => ⟨w,v::r,rfl,fun _ => rfl⟩,fun u => ⟨w++[u],r,rfl,fun _ => rfl⟩⟩
  have z : PairAt 8 0 (fun u v => v::[]::[]::[]::[]::[]::[]::a::u::r) :=
    ⟨fun v => ⟨[v,[],[],[],[],[],[],a],r,rfl,fun _ => rfl⟩,
      fun u => ⟨[],[]::[]::[]::[]::[]::[]::a::u::r,rfl,fun _ => rfl⟩⟩
  have l : a.length ≤ Flow.mass (port x a r) := by
    apply Flow.field
    unfold port
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  exact Flow.charge (p:=copyCode) ((saveAt h a [] l).next (Restrict.prependAt z a [] x l))

def copies : Nat → Piece
  | 0 => ⟨pass.code,Forge.price pass⟩
  | i+1 => Flow.join (copies i) copyP
def repeatHeader (j : Nat) (x : Bits) : Nat → Bits
  | 0 => x
  | i+1 => unary j (repeatHeader j x i)
theorem copiesOk (i j : Nat) (s : Bits) (r : Bank) :
    Executes (copies i) (port s (unary j []) r) (port (repeatHeader j s i) (unary j []) r) := by
  induction i with
  | zero => exact Flow.charge (p:=pass) (idle _ _)
  | succ i ih =>
    have h := copyOk (repeatHeader j s i) (unary j []) r
    rw [Restrict.front] at h
    exact Flow.link ih h
#print axioms copyOk
#print axioms copiesOk
end SatReview.Gen.Hist.VM.Resize
