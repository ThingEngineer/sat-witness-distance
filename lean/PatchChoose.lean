import PatchCalls
namespace SatReview.Gen.Hist.VM.Patch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def branch : Bool → Forge.Block
  | false => Start.twin 5 1
  | true => pass
def selectCode := Forge.fork 1 branch
def selectP : Piece := ⟨selectCode.code,Forge.price selectCode⟩
def pair (y z : Bits) (r : Bank) := []::y::[]::[]::[]::z::r
theorem fallback {d : Nat} (z : Bits) (r : Bank) (l : z.length ≤ d) :
    Good d (branch false) (pair [] z r) (pair z z r) :=
  twinOk (i:=4) (j:=0) (F:=fun a b => b::[]::[]::[]::a::r)
    ⟨fun b => ⟨[b,[],[],[]],r,rfl,fun _ => rfl⟩,
      fun a => ⟨[],[]::[]::[]::a::r,rfl,fun _ => rfl⟩⟩ z [] l

theorem selectOk (y z : Bits) (r : Bank) (p : y = [] ∨ y = [false] ∨ ∃ w, y = true::w) :
    Executes selectP (pair y z r) (pair (Patch.select y z) z r) := by
  have l : z.length ≤ Flow.mass (pair y z r) :=
    Flow.field (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  apply Flow.charge (p:=selectCode)
  cases p with
  | inl h =>
    cases h
    exact chooseEmpty [[]] ([]::[]::[]::z::r) branch (fallback z r l)
  | inr h =>
    cases h with
    | inl e =>
      cases e
      exact chooseBit [[]] [] ([]::[]::[]::z::r) false branch (fallback z r l)
    | inr e =>
      cases e with
      | intro w a =>
        cases a
        exact chooseBit [[]] w ([]::[]::[]::z::r) true branch (idle _ _)

theorem format (L : Nat) (x : Bits) :
    let y := Direct.report L x
    y = [] ∨ y = [false] ∨ ∃ w, y = true::w := by
  unfold Direct.report
  cases Selector.choose L x with
  | true => exact Or.inl rfl
  | false =>
    cases Direct.recover x [] with
    | hit w => exact Or.inr (Or.inr ⟨w,rfl⟩)
    | miss _ => exact Or.inr (Or.inl rfl)
#print axioms fallback
#print axioms selectOk
#print axioms format
end SatReview.Gen.Hist.VM.Patch
