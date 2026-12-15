import ClockMultiply
namespace SatReview.Gen.Hist.VM
open Names
def counting (p : Nat) (x : Bits) (d : Nat) (r : Bank) : Config :=
  ⟨p,x::[]::tally d::[]::r⟩

def mulTime (n d : Nat) := copyTime n*d+1+(2*(d*(n+1))+1)

theorem mulRun {P : Listing} {p : Nat} (l : Includes P p multiplyBlock) (x : Bits) (d : Nat) (r : Bank) :
    Route P (counting p x d r) (mulTime x.length d) (counting (p+11) x (d*(x.length+1)) r) := by
  have a := moveCount x 0 d r
  rw [Nat.zero_add] at a
  exact shiftRoute l (a.join (returnCount x 0 _ r))

def constCode : Nat → Nat → Listing
  | 0,_ => []
  | k+1,p => .put 2 false (p+1)::constCode k (p+1)

def powersCode : Nat → Nat → Listing
  | 0,_ => []
  | k+1,p => multiplyBlock.map (relocate p) ++ powersCode k (p+11)

def counter (c : Clock) := constCode c.factor 0 ++ powersCode c.power c.factor

theorem constLen (k p : Nat) : (constCode k p).length = k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih _)

theorem powerLen (k p : Nat) : (powersCode k p).length = 11*k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [powersCode,lenCat,ih,Nat.mul_succ,Nat.add_comm (11*k)]; rfl

theorem constRun {P : Listing} (k p : Nat) (l : Placed P p (constCode k p)) (x : Bits) (d : Nat) (r : Bank) :
    Route P (counting p x d r) k (counting (p+k) x (k+d) r) := by
  induction k generalizing p d with
  | zero => rw [Nat.zero_add]; exact Route.stay _
  | succ k ih =>
    have z : Placed P (p+1) (constCode k (p+1)) :=
      (placedParts (a:=[Ins.put 2 false (p+1)]) (b:=constCode k (p+1)) l).right
    have a := put2 (l 0 (.put 2 false (p+1)) rfl) x [] (tally d) ([]::r)
    have v := a.join (ih (p+1) z (d+1))
    rw [Nat.add_right_comm p 1,Nat.add_comm 1] at v
    rw [Nat.succ_add k d]
    exact v
#print axioms mulRun
#print axioms constLen
#print axioms powerLen
#print axioms constRun
end SatReview.Gen.Hist.VM
