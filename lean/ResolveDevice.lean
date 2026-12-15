import ResolveAccept
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def capacity (s : Nat) := K (s+3*s)
def allowance : Budget capacity :=
  ((Budget.fixed 2).mul (together Budget.size ((Budget.fixed 3).mul Budget.size))).add
    (Budget.fixed 1)
def cost := applyBudget (Forge.price code) allowance
def writer : Piece := ⟨code.code,cost.clock⟩

structure Legal {n : Nat} (a : Request n) (g : Bits) : Prop where
  size : n ≤ a.xs.length
  signs : Rebuild.positiveBus a.xs
  zero : a.p.zero.pos = true
  one : a.p.one.pos = true
  width : Width a.f
  prior : a.i ≤ g.length

variable {n : Nat} {a : Request n} {g : Bits}
theorem covers (h : Legal a g) (r : Bank) :
    Safe a (capacity (Flow.mass (entry a g r))) := by
  let s := Flow.mass (entry a g r)
  have t := Nat.mul_le_mul_right (s+3*s) (by decide : 1 ≤ 2)
  rw [Nat.one_mul] at t
  have k : s+1 ≤ capacity s := Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) t)
  have b := Nat.le_of_succ_le k
  have u (x : Bits) (hx : x ∈ entry a g r) : x.length ≤ s := Flow.field hx
  have y : inputSize a.f ≤ s := by
    apply Nat.le_trans (inputMinimum a.f)
    apply u
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have l : a.f.length ≤ s := Nat.le_trans (Nat.le_add_left _ _) y
  have m : n ≤ s := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) y)
  have p : a.i ≤ s := Nat.le_trans h.prior (u _ (.head _))
  refine ⟨⟨h.size,Nat.le_trans m b,Nat.le_trans (Nat.succ_le_succ (u _ ?_)) k,h.signs⟩,
    h.width,Nat.le_trans (Nat.succ_le_succ (u (digitsOf a.p.zero) ?_)) k,h.zero,
    ⟨h.one,Nat.le_trans (u _ ?_) b⟩,kMono (Nat.add_le_add p (Nat.mul_le_mul_left 3 l)),
    Nat.le_trans l b⟩
  all_goals
    repeat first | exact List.Mem.head _ | apply List.Mem.tail

theorem writerRun (h : Legal a g) (r : Bank) :
    Executes writer (entry a g r) (output a g r) := by
  let s := Flow.mass (entry a g r)
  exact (accept (covers h r) g r).sound.grow
    (Nat.le_trans (code.paid.covers (capacity s)) (cost.covers s))
theorem writerExact (h : Legal a g) (r : Bank) (coins : Bits) :
    run (Flow.program writer) (VM.pack (arena (entry a g r))) coins =
      (true,VM.pack (arena (output a g r))) :=
  Flow.execute (writerRun h r) coins
#print axioms covers
#print axioms writerRun
#print axioms writerExact
end SatReview.Gen.Hist.VM.Resolve
