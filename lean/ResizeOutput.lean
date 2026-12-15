import ResizeRead
namespace SatReview.Gen.Hist.VM.Resize
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def collect := Forge.each 7 Resize.send
def move := (⟨Query.transfer 6 4,_,Forge.lin 2 1⟩ : Forge.Block)
def writeP : Piece := ⟨(collect ;; Resize.move).code,Forge.price (collect ;; Resize.move)⟩

theorem writeOk (j : Nat) (x : Bits) (r : Bank) :
    Executes writeP (desk x [] j r)
      (Resize.fit j x::x.drop j::[]::[]::[]::[]::[]::[]::r) := by
  let d := Flow.mass (desk x [] j r)
  have l : (unary j []).length ≤ d := by
    apply Flow.field (x:=desk x [] j r)
    unfold desk Resize.before
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  rw [unarySize] at l
  have u : j ≤ d := Nat.le_trans (Nat.le_succ _) l
  let s := x.drop j
  let t := []::[]::[]::[]::[]::r
  have h : PairAt 2 0 (fun a b => b::s::a::t) :=
    ⟨fun b => ⟨[b,s],t,rfl,fun _ => rfl⟩,fun a => ⟨[],s::a::t,rfl,fun _ => rfl⟩⟩
  have f := movePair (liftPair h [[],[],[],[]]) (rev (Resize.fit j x) [])
  rw [undo,revLen,List.length_nil,Nat.add_zero,Resize.length] at f
  apply Flow.charge (p:=collect ;; Resize.move)
  exact (Forge.finish (Resize.scan d j x [] r) u).next
    (show Good d Resize.move _ _ from ⟨f.grow (Nat.succ_le_succ (Nat.mul_le_mul_left 2 u))⟩)
#print axioms writeOk
end SatReview.Gen.Hist.VM.Resize
