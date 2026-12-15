import OracleCode
namespace SatReview.Gen.Hist.VM
open Names
variable {ops : Code} {s : Config} {z : Bool × Bits}

def returned (p : Nat) (y : Bits) (r : Bank) : Config :=
  ⟨p,[]::y::[]::[]::r⟩

theorem guestSpace {t x y b packet : Bits} {r : Bank} {p : Nat}
    (h : Route (executeBlock ops) (simulate ops 16 oraclePorts ⟨0,packet,[]⟩ b r)
      (2*b.length+1) ⟨p,t::x::y::r⟩) :
    t.length + (x.length + y.length) ≤ spaceTime packet.length b.length := by
  have a : mass (t::x::y::r) ≤ mass (b::packet::[]::r)+(2*b.length+1) := routeMass h
  rw [frameMass,frameMass,Nat.add_assoc (mass r)] at a
  exact plusCancel a

def clearLimit (D : Nat) := D+1+(D+1+(D+1))

theorem returnGuest (packet b : Bits) (r : Bank)
    (h : Route (executeBlock ops) (simulate ops 16 oraclePorts ⟨0,packet,[]⟩ b ([]::r))
      (2*b.length+1) s) (a : Returns oraclePorts ([]::r) z s) :
    Route (executeBlock ops) s (clearLimit (spaceTime packet.length b.length))
      (returned (executeBlock ops).length z.snd r) := by
  rw [executeLen]
  cases a with
  | fault t x y =>
    have l := componentSpace (guestSpace h)
    exact ((clean13 ops t x (y::[]::r)).join
      ((clean14 ops t [] y ([]::r)).join (clean15 ops t ([]::[]::[]::r)))).weaken
      (Nat.add_le_add (Nat.succ_le_succ l.right.left)
        (Nat.add_le_add (Nat.succ_le_succ l.right.right) (Nat.succ_le_succ l.left)))
  | exit _ t x y =>
    have l := componentSpace (guestSpace h)
    exact ((clean14 ops t x y ([]::r)).join (clean15 ops t (x::[]::[]::r))).weaken
      (Nat.le_trans (Nat.add_le_add (Nat.succ_le_succ l.right.right) (Nat.succ_le_succ l.left))
        (Nat.le_add_left _ _))

def blockTime (s t : Nat) := movingTime s t + 1 + (2*t+1+clearLimit (spaceTime s t))

theorem blockRun (ops : Code) (x b : Bits) (r : Bank) :
    Route (executeBlock ops) (drawn 0 x b ([]::r)) (blockTime x.length b.length)
      (returned (executeBlock ops).length (execute ops b.length ⟨0,x,[]⟩ b).snd r) := by
  have h := placed (executeBlock ops)
  unfold executeBlock at h
  dsimp only at h
  have z := placedParts h
  have v := placedParts z.right
  have l : Includes (executeBlock ops) 0 changeOrder := z.left
  have a := shiftRoute l (reorder x b r)
  have t := pull3 (show At (executeBlock ops) 12 (.take 3 (pointer ops 16 13 0) 13 13) from rfl) b x [] [] r
  have p : Placed (executeBlock ops) 16 (interpreter ops 16 oraclePorts) := v.right
  cases interpreterRun p ⟨0,x,[]⟩ b ([]::r) with
  | intro u e => exact (a.join t).join (e.left.join (returnGuest x b r e.left e.right))
#print axioms guestSpace
#print axioms returnGuest
#print axioms blockRun
end SatReview.Gen.Hist.VM
