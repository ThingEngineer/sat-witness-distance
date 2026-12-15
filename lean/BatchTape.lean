import BatchCode
namespace SatReview.Gen.Hist.VM
open Names
variable (ops : Code)
theorem collectBits (b y u v w : Bits) (r : Bank) (n k : Nat) (l : n ≤ b.length) :
    Route (batchCode ops) ⟨1,[]::[]::y::b::tally n::u::v::w::tally k::r⟩ (4*n+1)
      ⟨6,[]::[]::rev (b.take n) y::b.drop n::[]::u::v::w::tally (n+k)::r⟩ := by
  induction n generalizing b y k with
  | zero =>
    rw [Nat.zero_add k]
    exact pull4 (bpc1 ops) [] [] y b [] _
  | succ n ih =>
    cases b with
    | nil => exact False.elim (Nat.not_succ_le_zero _ l)
    | cons a b =>
      rw [Nat.mul_succ,Nat.add_comm (4*n),Nat.add_assoc,Nat.succ_add n k]
      have p := pull4 (bpc1 ops) [] [] y (a::b) (tally (n+1)) (u::v::w::tally k::r)
      have q := push8 (bpc2 ops) [] [] y (a::b) (tally n) u v w (tally k) r
      have t := pull3 (bpc3 ops) [] [] y (a::b) (tally n::u::v::w::tally (k+1)::r)
      have z := (p.join q).join t
      cases a with
      | false => exact (z.join (put2 (bpc4 ops) [] [] y _)).join (ih b _ (k+1) (Nat.le_of_succ_le_succ l))
      | true => exact (z.join (put2 (bpc5 ops) [] [] y _)).join (ih b _ (k+1) (Nat.le_of_succ_le_succ l))

theorem orderBits (y z : Bits) (r : Bank) :
    Route (batchCode ops) ⟨6,z::[]::y::r⟩ (2*y.length+1) ⟨9,rev y z::[]::[]::r⟩ := by
  induction y generalizing z with
  | nil => exact take2 (bpc6 ops) z [] [] _
  | cons a y ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*y.length),Nat.add_assoc]
    have p := take2 (bpc6 ops) z [] (a::y) r
    cases a with
    | false => exact (p.join (put0 (bpc7 ops) z _)).join (ih _)
    | true => exact (p.join (put0 (bpc8 ops) z _)).join (ih _)

theorem rewindClock (t b u v w : Bits) (r : Bank) (n k : Nat) :
    Route (batchCode ops) ⟨9,t::[]::[]::b::tally k::u::v::w::tally n::r⟩ (2*n+1)
      ⟨11,t::[]::[]::b::tally (n+k)::u::v::w::[]::r⟩ := by
  induction n generalizing k with
  | zero =>
    rw [Nat.zero_add k]
    exact pull8 (bpc9 ops) t [] [] b (tally k) u v w [] r
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),Nat.add_assoc,Nat.succ_add n k]
    have z := pull8 (bpc9 ops) t [] [] b (tally k) u v w (tally (n+1)) r
    exact (z.join (push4 (bpc10 ops) t [] [] b (tally k) _)).join (ih (k+1))
#print axioms collectBits
#print axioms orderBits
#print axioms rewindClock
end SatReview.Gen.Hist.VM
