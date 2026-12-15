import MaskInstances
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def step := spill 2 3 ;; put 3 true ;; put 8 true ;; increment 2
theorem stepOk {d j : Nat} (hj : j ≤ d) (g i p m s : Bits) (r : Bank) :
    Good d step (g::i::Forge.binary j::p::[]::[]::[]::m::s::r)
      (g::i::Forge.binary (j+1)::(true::putNumber j p)::[]::[]::[]::m::(true::s)::r) := by
  have b := incrementOk hj [g,i] ((true::putNumber j p)::[]::[]::[]::m::(true::s)::r)
  have h0 := saveAt (i:=2) (j:=3) (F:=fun U V => g::i::U::V::[]::[]::[]::m::s::r)
    ⟨fun V => ⟨[g,i],V::[]::[]::[]::m::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[g,i,U],[]::[]::[]::m::s::r,rfl,fun _ => rfl⟩⟩ (Forge.binary j) (p) (Nat.le_trans (binSize j) hj)
  have h1 := write d [g,i,Forge.binary j] (packetWord (Forge.binary j) (p)) ([]::[]::[]::m::s::r) true
  have h2 := write d [g,i,Forge.binary j,(true::packetWord (Forge.binary j) (p)),[],[],[],m] (s) (r) true
  exact h0.next (h1.next (h2.next b))

def down : Nat → List Nat
  | 0 => []
  | j+1 => j::down j
def base (g i : Bits) (j : Nat) : Bank :=
  [g,i,Forge.binary j,Mask.table (down j),[],[],[]]

theorem countSteps {d n : Nat} (h : n ≤ d) (g i v : Bits) (r : Bank) :
    Forge.Walk d 7 step n (base g i 0 ++ (markers n v::[false]::r))
      (base g i n ++ (v::markers n [false]::r)) := by
  induction n generalizing v with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ n ih =>
    have u := Nat.le_of_succ_le h
    rw [← markersSucc]
    exact (ih u (true::v)).append (once (base g i n) v (markers n [false]::r)
      (stepOk u g i (Mask.table (down n)) v (markers n [false]) r))
#print axioms stepOk
#print axioms countSteps
end SatReview.Gen.Hist.VM.Roster
