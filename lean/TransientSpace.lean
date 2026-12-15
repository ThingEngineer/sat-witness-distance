import BatchPacket
namespace SatReview.Gen.Hist.VM
open Names
theorem massEdit (xs : Bank) (x y : Bits) (r : Bank) (l : y.length ≤ x.length+1) :
    mass (xs++(y::r)) ≤ mass (xs++(x::r))+1 := by
  induction xs with
  | nil =>
    have e := Nat.add_le_add_right l (mass r)
    rw [Nat.add_right_comm x.length 1] at e
    exact e
  | cons v xs ih =>
    have z := Nat.add_le_add_left ih v.length
    rw [← Nat.add_assoc v.length] at z
    exact z

theorem routeMass {P : Listing} {s u : Config} {n : Nat} (r : Route P s n u) :
    mass u.data ≤ mass s.data+n := by
  induction r with
  | stay => exact Nat.le_refl _
  | one h =>
    cases h with
    | put xs x ys => exact massEdit xs x _ ys (Nat.le_refl _)
    | take xs x ys => exact massEdit xs x (x.drop 1) ys (Nat.le_trans (dropAtMost x _) (Nat.le_succ _))
  | join _ _ a b =>
    rw [← Nat.add_assoc]
    exact Nat.le_trans b (Nat.add_le_add_right a _)
  | weaken _ l a => exact Nat.le_trans a (Nat.add_le_add_left l _)

theorem frameMass (t x y : Bits) (r : Bank) :
    mass (t::x::y::r) = mass r + (t.length + (x.length + y.length)) := by
  rw [mass,mass,mass,← Nat.add_assoc x.length,← Nat.add_assoc t.length,Nat.add_comm _ (mass r)]

def spaceTime (s n : Nat) := (n+(s+0)) + (2*n+1)

theorem usedSpace {ops : Code} {t x y b packet : Bits} {r : Bank} {p : Nat}
    (h : Route (batchCode ops) (simulate ops 27 batchPorts ⟨0,packet,[]⟩ b r)
      (2*b.length+1) ⟨p,t::x::y::r⟩) :
    t.length + (x.length + y.length) ≤ spaceTime packet.length b.length := by
  have a : mass (t::x::y::r) ≤ mass (b::packet::[]::r)+(2*b.length+1) := routeMass h
  rw [frameMass,frameMass,Nat.add_assoc (mass r)] at a
  exact plusCancel a
#print axioms massEdit
#print axioms routeMass
#print axioms frameMass
#print axioms usedSpace
end SatReview.Gen.Hist.VM
