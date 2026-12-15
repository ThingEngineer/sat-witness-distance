import ColumnsSpec
namespace SatReview.Gen.Hist.VM.Columns
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def body := simple 1 false true ;; spill 1 2 ;; put 2 true ;; Signal.bump
def base (g : Bits) (i : Nat) (u s : Bits) (r : Bank) :=
  g::Signal.digit i::u::s::r
theorem one {d i : Nat} (g u s : Bits) (r : Bank) (l : 2*(i+1) ≤ d) :
    Forge.Walk d 3 body 1 (base g i u (true::s) r)
      (base (pushGate (.alloc (liftA (aux i))) g) (i+1) (token (Signal.digit i) u) s r) := by
  let k := Signal.digit i
  let z := pushGate (.alloc (liftA (aux i))) g
  have p : k.length ≤ d := Nat.le_trans (binSize _)
    (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ _)) l)
  have a := simpleOk (d:=d) (i:=1) (r:=k::u::s::r)
    (liftA (aux i)) g false ⟨[],u::s::r,rfl,rfl⟩ p
  have b := saveAt (i:=1) (j:=2) (F:=fun U V => z::U::V::s::r)
    ⟨fun V => ⟨[z],V::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[z,U],s::r,rfl,fun _ => rfl⟩⟩ k u p
  apply once [g,k,u] s r
  exact a.next (b.next ((write d [z,k] (packetWord k u) (s::r) true).next
    (Signal.bumpOk l z (token k u::s::r))))
theorem walk {d i : Nat} (w : Bits) (g u : Bits) (r : Bank) (l : 2*(i+w.length) ≤ d) :
    Forge.Walk d 3 body w.length (base g i u (Roster.ticks w.length) r)
      (base (made w i g) (reserve w i).next (pending (reserve w i).value u) [false] r) := by
  induction w generalizing g i u with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons b w ih =>
    have m : 2*(i+1+w.length) ≤ d := by rw [Nat.add_right_comm i 1]; exact l
    have a := one g u (Roster.ticks w.length) r
      (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_right (i+1) _)) m)
    have t := a.append (ih _ _ m)
    rw [Nat.add_comm 1] at t
    rw [Columns.advance]
    exact t
#print axioms one
#print axioms walk
end SatReview.Gen.Hist.VM.Columns
