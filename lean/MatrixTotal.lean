import MatrixWeight
namespace SatReview.Gen.Hist.VM.Matrix
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {xs ys : Signals} {rs : RowsB} {i s : Nat} {g : Bits} {r : Bank}
theorem total (a : (outputBits xs []).length ≤ s) (b : (outputBits ys []).length ≤ s)
    (h : (stream xs.length rs).length ≤ s) (x : Tile.signed xs) (y : Tile.signed ys)
    (v : Matrix.valid ys rs) (u : i+rs.length*xs.length ≤ limit s) (g : Bits) :
    (finish xs ys rs i g).length ≤ chargeRow s*rs.length+g.length := by
  induction rs generalizing g i with
  | nil =>
    rw [List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact Nat.le_refl _
  | cons p rs ih =>
    have k : (cellBits xs.length p (stream xs.length rs)).length ≤ s := Nat.le_of_succ_le h
    have w := weight (Nat.le_trans (Nat.le_add_right _ _) u) a b k x y (v p (.head _))
    have m := (divide _ _ (divide _ _ k).right).right
    have t := ih m (fun z hz => v z (.tail _ hz)) (quota (p:=p) (ys:=ys) u)
      (MatchRow.written xs ys p.fst p.snd i g)
    rw [step,List.length_cons,Nat.mul_succ,Nat.add_assoc]
    have j : (MatchRow.written xs ys p.fst p.snd i g).length ≤ chargeRow s+g.length :=
      Nat.le_trans (Nat.le_of_eq (tapeWeight (logB xs ys p i).gates g)) (Nat.add_le_add_right w _)
    exact Nat.le_trans t (Nat.add_le_add_left j _)
def maximum (s : Nat) := chargeRow s*s+s
def fullCost : Budget maximum := together (Matrix.rowFee.mul Budget.size) Budget.size
theorem covered (x : Tile.signed xs) (y : Tile.signed ys) (v : Matrix.valid ys rs)
    (p : i ≤ g.length) :
    Matrix.Fits xs ys rs i g r (maximum (Flow.mass (Matrix.begin g i xs ys rs r))) := by
  let z := Matrix.begin g i xs ys rs r
  let n := Flow.mass z
  have a : (outputBits xs []).length ≤ n := by
    apply Flow.field (x:=z)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have b : (outputBits ys []).length ≤ n := by
    apply Flow.field (x:=z)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have h : (stream xs.length rs).length ≤ n := by
    apply Flow.field (x:=z)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have c : g.length ≤ n := Flow.field (x:=z) (.head _)
  have t : (VM.pack r).length ≤ n :=
    packedTail (arena (Matrix.begin g i xs ys rs [])) r
  have l := Nat.le_trans (minimum _ _) h
  have k : i+rs.length*xs.length ≤ limit n :=
    Nat.add_le_add (Nat.le_trans p c) (Nat.mul_le_mul l (Nat.le_trans (outputBounds xs []).left a))
  have m : n ≤ maximum n := Nat.le_add_left _ _
  exact ⟨p,Nat.le_trans a m,Nat.le_trans b m,Nat.le_trans h m,Nat.le_trans t m,
    Nat.le_trans (total a b h x y v k g) (Nat.add_le_add (Nat.mul_le_mul_left _ l) c)⟩
#print axioms total
#print axioms covered
end SatReview.Gen.Hist.VM.Matrix
