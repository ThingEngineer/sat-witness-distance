import LeastSeed
namespace SatReview.Gen.Hist.VM.Least
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def program := Least.setup ;; each 18 buildStep
def capacity (s : Nat) := s+cost s s
def fee : Budget capacity :=
  together Budget.size (together (((lin 2 2).mul Budget.size)) (Budget.fixed 1))
def device : Piece := ⟨Least.program.code,(applyBudget (Forge.price Least.program) fee).clock⟩
def result (k n : Nat) (r : Bank) := prefixB k n ++ ([]::[]::r)
theorem generated (k n : Nat) (r : Bank) (h : Walsh.triples n < 2^k) :
    Executes device (seeds k n r) (result k n r) := by
  let x := seeds k n r
  let s := Flow.mass x
  let d := capacity s
  have w : s ≤ d := Nat.le_add_right _ _
  have l : (Roster.ticks k).length ≤ s := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have m : (Roster.ticks n).length ≤ s := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have p : (Roster.ticks (2^k)).length ≤ s := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have u := Character.marks l
  have v := Character.marks m
  have q : cost k n ≤ d := Nat.le_trans (Nat.succ_le_succ
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 u) 2) v)) (Nat.le_add_left _ _)
  have z := iterate n ([]::r) (Nat.le_trans u w) (Nat.le_trans p w) q h (Nat.le_refl _)
  rw [Nat.sub_self] at z
  have t : Good d Least.program x (result k n r) :=
    (init n r (Nat.le_trans u w)).next
      (Forge.Walk.exit (prefixB k n) [] ([]::r) z (Nat.le_trans v w))
  exact t.sound.grow (Nat.le_trans (Least.program.paid.covers d)
    ((applyBudget (Forge.price Least.program) fee).covers s))
theorem exact (k n : Nat) (r : Bank) (h : Walsh.triples n < 2^k) (coins : Bits) :
    run (Flow.program device) (VM.pack (arena (seeds k n r))) coins =
      (true,VM.pack (arena (result k n r))) :=
  Flow.execute (generated k n r h) coins
#print axioms generated
#print axioms exact
end SatReview.Gen.Hist.VM.Least
