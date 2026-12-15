import CascadeReturn
namespace SatReview.Gen.Hist.VM.Cascade
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {b : Gen.Block} {xs : Signals} {i n j D : Nat} {g s : Bits} {r : Bank}
def enter (b : Gen.Block) (xs : Signals) (i n j : Nat) (g s : Bits) (r : Bank) :=
  Duplex.entry b xs i n g (Roster.ticks j) s [] r
def middle := put 8 false ;; block center
theorem phases (h : Cover b xs i n j g s r D) (l : b.width*(n+1) ≤ xs.length)
    (w : Columns.rectangular b) (a : Tile.signed xs) :
    ∃ u v, Laps (volume D) 8 (block Cascade.down) n (enter b xs i n j g s r) u ∧
      Good (volume D) middle u v ∧
      Forge.Walk (volume D) 12 (block Cascade.up) n v (endAt b xs i n j g s r) := by
  induction n generalizing xs i j g s with
  | zero =>
    let x := Panels.front b xs i g
    let z := Duplex.tail b (Roster.ticks j) s [] r
    have p := Forge.done (volume D) (block Cascade.down) x [] z
    have c := Cascade.charge (centerOk b xs i g (Roster.ticks j) s r w a (enough l) h.key)
      (downPaid h (Nat.le_refl _))
    have m := (Forge.write (volume D) x [] z false).next c
    have t := first b xs i g (enough l)
    dsimp only [endAt]
    rw [t.left,t.right.left,t.right.right,rest,Nat.mul_one]
    exact ⟨_,_,p,m,Forge.Walk.nil _ _ _ _⟩
  | succ n ih =>
    have t := ih (Cascade.next h l) (fewer l) (Duplex.signs xs b.width a).right
    have z := Cascade.charge (downOk b xs i n g (Roster.ticks j) s r w a (enough l) h.key)
      (downPaid h (Nat.le_succ n))
    cases t with
    | intro u t => cases t with
      | intro v q =>
        exact ⟨u,v,lap (Panels.front b xs i g) (Roster.ticks n) (Duplex.tail b (Roster.ticks j) s [] r)
          z q.left,q.right.left,q.right.right.append (unwind h l)⟩
#print axioms phases
end SatReview.Gen.Hist.VM.Cascade
