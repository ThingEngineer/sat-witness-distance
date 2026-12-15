import QueryArithmetic
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
open Iso.Budget
variable {S N : Nat → Nat}
def readFee (s : Budget S) : Budget (fun i => Schedule.readTime (S i)) :=
  (timesK 3 s).add (timesK 2 s)
def saveFee (s : Budget S) : Budget (fun i => Schedule.saveTime (S i)) :=
  (fixed 1).add (timesK 2 s)
def productFee (a : Budget S) (b : Budget N) :
    Budget (fun i => productTime (S i) (N i)) :=
  let v := (((fixed 1).add (readFee b)).add (fixed 1)).mul a
  (v.add (fixed 1)).add ((b.add (fixed 1)).add (timesK 2 (a.mul b)))

def charges (s : Budget S) (n : Budget N) : (e : Expr) →
    Budget (fun i => evalAt (S i) (N i) e) × Budget (fun i => effort (S i) (N i) e)
  | .value a => ⟨fixed a,fixed ((twiceTime a+1)*(digits a a).length)⟩
  | .size => ⟨s.add (fixed 1),(readFee s).add (fixed 1)⟩
  | .vars => ⟨n,readFee n⟩
  | .times a b =>
    let u := charges s n a
    let v := charges s n b
    ⟨u.fst.mul v.fst,((u.snd.add (saveFee u.fst)).add v.snd).add (productFee u.fst v.fst)⟩

theorem computationPaid (e : Expr) (s : Budget S) (n : Budget N) (i : Nat) :
    effort (S i) (N i) e ≤ (charges s n e).snd.clock.bound i := (charges s n e).snd.covers i

theorem ordered {s n t k : Nat} (h : s ≤ t) (v : n ≤ k) (e : Expr) :
    evalAt s n e ≤ evalAt t k e ∧ effort s n e ≤ effort t k e := by
  have readL {x y : Nat} (l : x ≤ y) : Schedule.readTime x ≤ Schedule.readTime y :=
    Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left 3 l))
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 l))
  induction e with
  | value => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | size => exact ⟨Nat.succ_le_succ h,Nat.succ_le_succ (readL h)⟩
  | vars => exact ⟨v,readL v⟩
  | times a b u w =>
    have y := Nat.mul_le_mul u.left w.left
    have z := Nat.add_le_add_left (Nat.succ_le_succ (Nat.mul_le_mul_left 2 u.left)) 1
    have l := Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ
      (Nat.add_le_add_left (readL w.left) 1)) u.left)
    have r := Nat.add_le_add (Nat.succ_le_succ w.left) (Nat.succ_le_succ (Nat.mul_le_mul_left 2 y))
    exact ⟨y,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add u.right z) w.right)
      (Nat.add_le_add l r)⟩
#print axioms computationPaid
#print axioms ordered
end SatReview.Gen.Hist.VM.Query
