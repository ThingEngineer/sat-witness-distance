import LeastMachine
namespace SatReview.Gen.Hist.VM.Addressing
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def double := put 5 true ;; put 5 true
def bank (g i a x s : Bits) (r : Bank) := g::i::a::x::[]::s::r
theorem more (d k n : Nat) (g i a : Bits) (r : Bank) :
    Forge.Walk d 3 Addressing.double k (bank g i a (Roster.ticks k) (Roster.ticks n) r)
      (bank g i a [false] (Roster.ticks (n+(k+k))) r) := by
  induction k generalizing n with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    let s := Roster.ticks k
    let t := Roster.ticks n
    let u := [g,i,a,s,[]]
    have h := (write d u t r true).next (write d u (true::t) r true)
    have b := (once [g,i,a] s ([]::t::r) h).append (ih (n+2))
    rw [Nat.add_comm 1 k,Nat.add_right_comm n 2] at b
    rw [Nat.succ_add k (k+1)]
    exact b
def repeatK := Start.twin 7 3 ;; each 3 Addressing.double
def cells (g i a : Bits) (n : Nat) :=
  [g,i,a,[],[],Roster.ticks n]
theorem repeatOk {d k : Nat} (n : Nat) (g i a s : Bits) (r : Bank)
    (l : (Roster.ticks k).length ≤ d) :
    Good d repeatK (cells g i a n ++ (s::Roster.ticks k::r))
      (cells g i a (n+(k+k)) ++ (s::Roster.ticks k::r)) := by
  let t := Roster.ticks n
  have h := twinOk (i:=6) (j:=2) (F:=fun U V => i::a::V::[]::t::s::U::r)
    ⟨fun V => ⟨[i,a,V,[],t,s],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[i,a],[]::t::s::U::r,rfl,fun _ => rfl⟩⟩ (Roster.ticks k) g l
  exact h.next (Forge.Walk.exit [g,i,a] [] ([]::Roster.ticks (n+(k+k))::s::Roster.ticks k::r)
    (more d k n g i a (s::Roster.ticks k::r)) (Character.marks l))
#print axioms more
#print axioms repeatOk
end SatReview.Gen.Hist.VM.Addressing
