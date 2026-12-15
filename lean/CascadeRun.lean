import CascadeProof
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {b : Gen.Block} {xs : Signals} {i n j D : Nat} {g s : Bits} {r : Bank}
def code := each 8 (block Cascade.down) ;; middle ;; each 12 (block Cascade.up)
def output (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) (r : Bank) :=
  let v := value b xs i n
  top v.value v.next (Cascade.print b xs i n g) [] [] (trail b (rest b xs n) r)
theorem generated (h : Cover b xs i n 0 g [] r D) (l : b.width*(n+1) ≤ xs.length)
    (w : Columns.rectangular b) (a : Tile.signed xs) :
    Good (volume D) Cascade.code (enter b xs i n 0 g [] r) (Cascade.output b xs i n g r) := by
  have k : n ≤ volume D := Nat.le_trans h.cnt (Nat.le_add_left _ _)
  let t := value b xs i n
  let y := Cascade.print b xs i n g
  let x := [y,Signal.digit t.next,[],[],[false],[],outputBits t.value [],[],[],[],[],[]]
  cases phases h l w a with
  | intro u p => cases p with
    | intro v z =>
      have f := Forge.Walk.exit x [] ([]::trail b (rest b xs n) r) z.right.right k
      exact (Forge.finish z.left k).next (z.right.left.next f)
def initial (b : Gen.Block) (xs : Signals) (i n : Nat) (g : Bits) (r : Bank) :=
  enter b xs i n 0 g [] r
theorem cover (p : i ≤ g.length) (t : (Cascade.print b xs i n g).length ≤ D) :
    Cover b xs i n 0 g [] r (Flow.mass (Cascade.initial b xs i n g r)+D) := by
  let x := Cascade.initial b xs i n g r
  have u := Nat.le_add_right (Flow.mass x) D
  exact ⟨p,Nat.le_trans (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) u,
    Nat.le_trans (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) u,
    Nat.le_trans (Character.marks (k:=n) (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) u,
    Nat.le_trans (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) u,
    Nat.le_trans (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) u,Nat.zero_le _,
    Nat.le_trans (packedTail (arena (Cascade.initial b xs i n g [])) r) u,
    Nat.le_trans t (Nat.le_add_left _ _)⟩
#print axioms generated
#print axioms cover
end SatReview.Gen.Hist.VM.Cascade
