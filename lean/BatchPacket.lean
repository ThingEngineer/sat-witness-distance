import BatchTape
namespace SatReview.Gen.Hist.VM
open Names
variable (ops : Code)

theorem copyPacket (t x y z b u v w : Bits) (r : Bank) :
    Route (batchCode ops) ⟨11,t::y::z::b::u::v::w::x::r⟩ (3*x.length+1)
      ⟨16,t::rev x y::rev x z::b::u::v::w::[]::r⟩ := by
  induction x generalizing y z with
  | nil => exact pull7 (bpc11 ops) t y z b u v w [] r
  | cons a x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*x.length),Nat.add_assoc]
    have p := pull7 (bpc11 ops) t y z b u v w (a::x) r
    cases a with
    | false =>
      exact ((p.join (put1 (bpc12 ops) t y _)).join (put2 (bpc14 ops) t _ z _)).join (ih _ _)
    | true =>
      exact ((p.join (put1 (bpc13 ops) t y _)).join (put2 (bpc15 ops) t _ z _)).join (ih _ _)

theorem storePacket (t x y z b u v w : Bits) (r : Bank) :
    Route (batchCode ops) ⟨16,t::y::x::b::u::v::w::z::r⟩ (2*x.length+1)
      ⟨pointer ops 27 19 0,t::y::[]::b::u::v::w::rev x z::r⟩ := by
  induction x generalizing z with
  | nil => exact take2 (bpc16 ops) t y [] _
  | cons a x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
    have p := take2 (bpc16 ops) t y (a::x) (b::u::v::w::z::r)
    cases a with
    | false => exact (p.join (push7 (bpc17 ops) t y x b u v w z r)).join (ih _)
    | true => exact (p.join (push7 (bpc18 ops) t y x b u v w z r)).join (ih _)

def bankTail (x b : Bits) (n k : Nat) (w : Bits) (r : Bank) : Bank :=
  b::tally n::tally k::w::rev x []::[]::r
def batchState (p : Nat) (x b : Bits) (n k : Nat) (w : Bits) (r : Bank) : Config :=
  ⟨p,[]::[]::[]::bankTail x b n k w r⟩
def prepareTime (s n : Nat) := 1+(4*n+1)+(2*n+1)+(2*n+1)+(3*s+1)+(2*s+1)

theorem startCall (x b : Bits) (n k : Nat) (w : Bits) (r : Bank) (e : n ≤ b.length) :
    Route (batchCode ops) (batchState 0 x b n (k+1) w r) (prepareTime x.length n)
      (simulate ops 27 batchPorts ⟨0,x,[]⟩ (b.take n) (bankTail x (b.drop n) n k w r)) := by
  let v := rev x []
  let u := tally k
  let t := b.take n
  let z := b.drop n
  have a := pull5 (bpc0 ops) [] [] [] b (tally n) (tally (k+1)) (w::v::[]::r)
  have s := collectBits ops b [] u w v r n 0 e
  have d := orderBits ops (rev t []) [] (z::[]::u::w::v::tally n::r)
  have f : t.length = n := (splitTape n b e).left
  rw [revLen,List.length_nil,Nat.add_zero,undo,f] at d
  have j := rewindClock ops t z u w v r n 0
  have y := copyPacket ops t (rev x []) [] [] z (tally n) u w ([]::r)
  rw [revLen,List.length_nil,Nat.add_zero,undo] at y
  exact ((((a.join s).join d).join j).join y).join (storePacket ops t x x [] z (tally n) u w ([]::r))
#print axioms copyPacket
#print axioms storePacket
#print axioms startCall
end SatReview.Gen.Hist.VM
