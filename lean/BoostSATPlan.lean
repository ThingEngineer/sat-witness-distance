import BoostSATZeros
namespace SatReview.Gen.Hist.VM.BoostSAT
open Names Iso
def calls (d L : Nat) := L+L+d+1
def width (m : Program) (L : Nat) := m.clock.bound (SelfReduce.space L L)
def stage (m : Program) (d L : Nat) := calls d L * width m L
def supply (m : Program) (d L : Nat) := L * stage m d L
def fee (m : Program) (d : Nat) : Budget (supply m d) :=
  let s := Budget.size
  let k := ((s.add s).add (Budget.fixed d)).add (Budget.fixed 1)
  s.mul (k.mul (applyBudget m.clock (s.add (s.mul (s.add (Budget.fixed 5))))))

theorem capacity {n L : Nat} (h : n ≤ L) :
    SelfReduce.space n L ≤ SelfReduce.space L L :=
  Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_right h _)) _

theorem amplified {n L : Nat} (h : n ≤ L) (d : Nat) :
    (n+1)*(2^n*d) ≤ 2^(calls d L) := by
  have a : n+1 ≤ 2^L := Nat.le_trans (Nat.succ_le_succ h) (powerLower _)
  have b : d ≤ 2^d := Nat.le_trans (Nat.le_succ _) (powerLower _)
  rw [calls,Nat.pow_succ,powerSum,powerSum,Rank.reassoc (2^L) (2^L)]
  have e := Nat.mul_le_mul a (Nat.mul_le_mul (Nat.pow_le_pow_of_le_right (by decide : 0 < 2) h) b)
  exact Nat.le_trans e (by rw [Nat.mul_comm _ 2,twiceN]; exact Nat.le_add_right _ _)

variable {n : Nat}
def recover (m : Program) (d : Nat) (g : CNF n) (b : Bits) :=
  let L := (putCNF g []).length
  SelfReduce.search n (stage m d L) (judge m (width m L) (calls d L)) n
    (SelfReduce.start g) (b.take (n*stage m d L))
def success (m : Program) (d : Nat) (g : CNF n) (b : Bits) :=
  SelfReduce.valid g (recover m d g b)

theorem exact (m : Program) (h : ∀ y, satLanguage y ↔ accepts m y []) (d : Nat)
    (g : CNF n) (w : Width g) (a : Has g) :
    success m d g (tally (supply m d (putCNF g []).length)) = true := by
  let L := (putCNF g []).length
  have u := declaredBound g []
  have l : n*stage m d L ≤ supply m d L := Nat.mul_le_mul_right _ u
  cases Nat.le.dest l with
  | intro k e =>
    unfold success recover
    dsimp only
    rw [← e,(zeros _ _).left]
    exact absolute m h _ _ (Nat.succ_pos _) (monotoneClock m.clock (capacity u))
      (SelfReduce.beginLive g w a) (SelfReduce.startFits g)
#print axioms capacity
#print axioms amplified
#print axioms exact
end SatReview.Gen.Hist.VM.BoostSAT
