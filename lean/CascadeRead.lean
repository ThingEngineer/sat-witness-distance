import CascadeCopy
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def deck (g i y h s : Bits) (r : Bank) :=
  g::i::[]::[]::[false]::[]::y::[]::[]::[]::[]::[]::h::s::r
def pop : Piece := ⟨(fetch 13 5).code,Forge.price (fetch 13 5)⟩
theorem popOk (g i x y h s : Bits) (r : Bank) :
    Executes pop (deck g i y h (packetWord x s) r)
      (g::i::[]::[]::[false]::x::y::[]::[]::[]::[]::[]::h::s::r) := by
  let a := deck g i y h (packetWord x s) r
  have u := Flow.field (x:=a) (b:=packetWord x s) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
  rw [packetLen,Nat.mul_comm,Nat.mul_succ,Nat.mul_one] at u
  have p : x.length ≤ Flow.mass a :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_succ _)
      (Nat.le_trans (Nat.le_add_right _ _) u))
  apply Flow.charge (p:=fetch 13 5)
  exact fetchAt (i:=13) (j:=5) (F:=fun U V => g::i::[]::[]::[false]::V::y::[]::[]::[]::[]::[]::h::U::r)
    ⟨fun V => ⟨[g,i,[],[],[false],V,y,[],[],[],[],[],h],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,[],[],[false]],y::[]::[]::[]::[]::[]::h::U::r,rfl,fun _ => rfl⟩⟩ x s p
theorem reverseOk (g i : Bits) (xs : Signals) (r : Bank) :
    Executes Complete.rev (Columns.stack g i (pending xs [false]) [] r)
      (Columns.stack g i [] (outputBits xs []) r) := by
  have p : (pending xs [false]).length ≤ Flow.mass (Columns.stack g i (pending xs [false]) [] r) :=
    Flow.field (x:=Columns.stack g i (pending xs [false]) [] r) (.tail _ (.tail _ (.head _)))
  rw [Panels.sameSize] at p
  have a := outputBounds xs []
  apply Flow.charge (p:=Columns.reverseCode)
  exact Columns.reverseOk xs g i [] r (fun x hx => Nat.le_trans (a.right.right x hx) p)
    (Nat.le_trans a.left p)
#print axioms popOk
#print axioms reverseOk
end SatReview.Gen.Hist.VM.Cascade
