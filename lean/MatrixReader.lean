import MatrixRead
namespace SatReview.Gen.Hist.VM.Matrix
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def panel (g : Bits) (i : Nat) (xs ys : Signals) :=
  [g,Signal.digit i,[],[],[],[],[],[],outputBits ys [],outputBits xs []]
def desk (g : Bits) (i : Nat) (xs ys : Signals) (s : Bits) (r : Bank) :=
  panel g i xs ys ++ (s::r)
def begin (g : Bits) (i : Nat) (xs ys : Signals) (rs : RowsB) (r : Bank) :=
  desk g i xs ys (stream xs.length rs) r
def reader : Piece := ⟨Read.code,Forge.price Read⟩
theorem divide {d : Nat} (w s : Bits) (h : (packetWord w s).length ≤ d) :
    w.length ≤ d ∧ s.length ≤ d := by
  rw [packetLen] at h
  have a := Nat.mul_le_mul_right w.length (by decide : 1 ≤ 2)
  rw [Nat.one_mul] at a
  exact ⟨Nat.le_trans a (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _) h)),
    Nat.le_trans (Nat.le_add_left _ _) h⟩
theorem readOk (g : Bits) (i : Nat) (xs ys : Signals) (p : Nat × Bits) (s : Bits) (r : Bank) :
    Executes reader (desk g i xs ys (cellBits xs.length p s) r)
      (MatchRow.source xs ys p.fst i p.snd g (outputBits xs []::s::r)) := by
  let x := desk g i xs ys (cellBits xs.length p s) r
  have h : (cellBits xs.length p s).length ≤ Flow.mass x := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have b : (outputBits xs []).length ≤ Flow.mass x := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have v := divide _ _ h
  exact Flow.charge (p:=Read) (ReadOk g _ _ _ _ _ s r v.left (divide _ _ v.right).left b)
#print axioms divide
#print axioms readOk
end SatReview.Gen.Hist.VM.Matrix
