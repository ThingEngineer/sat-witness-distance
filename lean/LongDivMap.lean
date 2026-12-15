import LongDivDevice
namespace SatReview.Gen.Hist.VM.LongDiv
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem encoded {b : Nat} (p : 0 < b) (n : Nat) (z : Bits) (r : Bank) :
    Executes machine (LongDiv.input (Forge.binary n) z b r)
      (result (Forge.binary (n/b)) z (n%b) r) := by
  have a := division p (Forge.binary n) z r
  rw [binValue] at a
  exact a
theorem exactDivision {b : Nat} (p : 0 < b) (n : Nat) (z : Bits) (r : Bank) (coins : Bits) :
    run (Flow.program machine) (VM.pack (arena (LongDiv.input (Forge.binary n) z b r))) coins =
      (true,VM.pack (arena (result (Forge.binary (n/b)) z (n%b) r))) :=
  Flow.execute (encoded p n z r) coins
theorem tail {b x P q : Nat} (l : b ≤ P) (h : b*q ≤ x) :
    (P-b)*q+x = P*q+(x-b*q) := by
  have e : (P-b)*q+b*q = P*q := by rw [← Rank.addProduct,cancelSub l]
  rw [← e,Nat.add_assoc,Nat.add_comm (b*q),cancelSub h]
theorem full {b q x : Nat} (h : 0 < b) : x/b < q ↔ x < b*q := by
  constructor
  · intro u
    have y := Rank.blockLt u (Nat.mod_lt x h)
    rw [Nat.add_comm,qrDecomp] at y
    exact y
  · exact earlyQuot h
def mapped (w : Nat) (m : MapData) (x : Nat) :=
  let b := m.kept.length
  if x/b < m.q then 2^w*(x/b)+m.kept.getD (x%b) 0
  else (2^w-b)*m.q+x
theorem correct {w : Nat} {m : MapData} (h : Table w m) (x : Nat) :
    mapped w m x = phi w m x := by
  unfold mapped phi
  dsimp only
  cases Nat.lt_or_ge x (m.kept.length*m.q) with
  | inl z => rw [if_pos ((full h.pos).mpr z),if_pos z]
  | inr z =>
    have e := fun u => Nat.not_le_of_gt u z
    rw [if_neg (fun u => e ((full h.pos).mp u)),if_neg e]
    exact LongDiv.tail h.size z
#print axioms encoded
#print axioms exactDivision
#print axioms tail
#print axioms full
#print axioms correct
end SatReview.Gen.Hist.VM.LongDiv
