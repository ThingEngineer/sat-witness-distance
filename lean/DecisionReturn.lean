import DecisionCode
namespace SatReview.Gen.Hist.VM.Decision
open Names Iso Aff
variable {ops : Code} {s : Config} {z : Bool × Bits}

def reported (p : Nat) (v : Bool) (r : Bank) : Config :=
  ⟨p,[]::[]::[]::[v]::r⟩

theorem guestSpace {t x y b packet : Bits} {r : Bank} {p : Nat}
    (h : Route (machine ops) (simulate ops 18 ports ⟨0,packet,[]⟩ b r)
      (2*b.length+1) ⟨p,t::x::y::r⟩) :
    t.length + (x.length + y.length) ≤ spaceTime packet.length b.length := by
  have a : mass (t::x::y::r) ≤ mass (b::packet::[]::r)+(2*b.length+1) := routeMass h
  rw [frameMass,frameMass,Nat.add_assoc (mass r)] at a
  exact plusCancel a

theorem record (v : Bool) (t x y : Bits) (r : Bank) :
    Route (machine ops) ⟨ports.exit v,t::x::y::[]::r⟩ 1 ⟨15,t::x::y::[v]::r⟩ := by
  cases v with
  | false => exact push3 (show At (machine ops) 13 (.put 3 false 15) from rfl) t x y [] r
  | true => exact push3 (show At (machine ops) 14 (.put 3 true 15) from rfl) t x y [] r

theorem returnGuest (packet b : Bits) (r : Bank)
    (h : Route (machine ops) (simulate ops 18 ports ⟨0,packet,[]⟩ b ([]::r))
      (2*b.length+1) s) (a : Returns ports ([]::r) z s) :
    Route (machine ops) s (1+clearLimit (spaceTime packet.length b.length))
      (reported (machine ops).length z.fst r) := by
  rw [executeLen]
  cases a with
  | fault t x y =>
    have l := componentSpace (guestSpace h)
    exact (record false t x y r).join (((clean15 ops t x (y::[false]::r)).join
      ((clean16 ops t [] y ([false]::r)).join (clean17 ops t ([]::[]::[false]::r)))).weaken
      (Nat.add_le_add (Nat.succ_le_succ l.right.left)
        (Nat.add_le_add (Nat.succ_le_succ l.right.right) (Nat.succ_le_succ l.left))))
  | exit v t x y =>
    have l := componentSpace (guestSpace h)
    exact (record v t x y r).join (((clean15 ops t x (y::[v]::r)).join
      ((clean16 ops t [] y ([v]::r)).join (clean17 ops t ([]::[]::[v]::r)))).weaken
      (Nat.add_le_add (Nat.succ_le_succ l.right.left)
        (Nat.add_le_add (Nat.succ_le_succ l.right.right) (Nat.succ_le_succ l.left))))

def time (s t : Nat) := movingTime s t + 1 + (2*t+1+(1+clearLimit (spaceTime s t)))

theorem simulateRun (ops : Code) (x b : Bits) (r : Bank) :
    Route (machine ops) (drawn 0 x b ([]::r)) (time x.length b.length)
      (reported (machine ops).length (execute ops b.length ⟨0,x,[]⟩ b).fst r) := by
  have h := placed (machine ops)
  unfold machine at h
  dsimp only at h
  have z := placedParts h
  have v := placedParts z.right
  have l : Includes (machine ops) 0 changeOrder := z.left
  have a := shiftRoute l (reorder x b r)
  have t := pull3 (show At (machine ops) 12 (.take 3 (pointer ops 18 13 0) 13 13) from rfl) b x [] [] r
  have p : Placed (machine ops) 18 (interpreter ops 18 ports) := v.right
  cases interpreterRun p ⟨0,x,[]⟩ b ([]::r) with
  | intro u e => exact (a.join t).join (e.left.join (returnGuest x b r e.left e.right))
#print axioms guestSpace
#print axioms record
#print axioms returnGuest
#print axioms simulateRun
end SatReview.Gen.Hist.VM.Decision
