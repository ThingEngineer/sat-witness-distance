import AddressingMarks
namespace SatReview.Gen.Hist.VM.Addressing
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def count := put 5 false ;; Start.twin 8 6 ;; each 6 repeatK
theorem iterations {d k : Nat} (c n : Nat) (g i a : Bits) (r : Bank)
    (l : (Roster.ticks k).length ≤ d) :
    Forge.Walk d 6 repeatK c
      (cells g i a n ++ (Roster.ticks c::Roster.ticks k::r))
      (cells g i a (n+(k+k)*c) ++ ([false]::Roster.ticks k::r)) := by
  induction c generalizing n with
  | zero => rw [Nat.mul_zero]; exact Forge.Walk.nil _ _ _ _
  | succ c ih =>
    have h := once (cells g i a n) (Roster.ticks c) (Roster.ticks k::r)
      (repeatOk n g i a (Roster.ticks c) r l)
    have b := h.append (ih (n+(k+k)))
    rw [Nat.add_comm 1 c,Nat.add_right_comm n (k+k)] at b
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact b
def input (g i a : Bits) (k c : Nat) (r : Bank) :=
  g::i::a::[]::[]::[]::[]::Roster.ticks k::Roster.ticks c::r
theorem countOk {d k c : Nat} (g i a : Bits) (r : Bank)
    (l : (Roster.ticks k).length ≤ d) (q : (Roster.ticks c).length ≤ d) :
    Good d Addressing.count (Addressing.input g i a k c r)
      (cells g i a ((k+k)*c) ++ ([]::Roster.ticks k::Roster.ticks c::r)) := by
  let w := Roster.ticks k
  let v := Roster.ticks c
  have h := write d [g,i,a,[],[]] [] ([]::w::v::r) false
  have m := twinOk (i:=7) (j:=5) (F:=fun U V => i::a::[]::[]::[false]::V::w::U::r)
    ⟨fun V => ⟨[i,a,[],[],[false],V,w],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,a,[],[],[false]],w::U::r,rfl,fun _ => rfl⟩⟩ v g q
  have z := iterations c 0 g i a (v::r) l
  rw [Nat.zero_add] at z
  exact h.next (m.next (Forge.Walk.exit (cells g i a ((k+k)*c)) [] (w::v::r) z
    (Character.marks q)))
#print axioms iterations
#print axioms countOk
end SatReview.Gen.Hist.VM.Addressing
