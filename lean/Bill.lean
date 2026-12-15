import Packet
namespace SatReview.Gen.Hist
open Names
variable {D L : Nat} {base d : Input} {p : Rule} {a : Answers}

-- A trace of exactly the questions made by drive. Store the input state
-- before each call so the actual physical query and clock can be recovered.
def traceCalls (p : Rule) (a : Answers) : Nat → Input → List Input × Input
  | 0, d => ([],d)
  | k+1, d =>
    if threshold d ≤ d.limit then
      let r := traceCalls p a k (advance p a d)
      (d :: r.fst,r.snd)
    else ([],d)

theorem traceFinal (k : Nat) (d : Input) :
    (traceCalls p a k d).snd = drive p a k d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [traceCalls,drive]
    cases Nat.lt_or_ge d.limit (threshold d) with
    | inl l => rw [if_neg (Nat.not_le_of_gt l),if_neg (Nat.not_le_of_gt l)]
    | inr l => rw [if_pos l,if_pos l]; exact ih _

def charge (m : Program) : List Input → Nat
  | [] => 0
  | d :: ds => oracleCharge m d + charge m ds

theorem billBound (m : Program) (limit rate : Nat)
    (ok : ∀ q, Reach p a base q → q.maps.length < limit → threshold q ≤ q.limit →
      oracleCharge m q ≤ rate)
    (k : Nat) (h : Reach p a base d) (r : d.maps.length + k ≤ limit) :
    charge m (traceCalls p a k d).fst ≤ k*rate := by
  induction k generalizing d with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [traceCalls]
    cases Nat.lt_or_ge d.limit (threshold d) with
    | inl l => rw [if_neg (Nat.not_le_of_gt l)]; exact Nat.zero_le _
    | inr l =>
      rw [if_pos l,Nat.succ_mul,Nat.add_comm _ rate]
      have y : (advance p a d).maps.length + k ≤ limit := by
        have z : (advance p a d).maps.length = d.maps.length+1 := rfl
        rw [z,Nat.succ_add]
        exact r
      have t := ok d h (Nat.le_trans (Nat.le_add_right _ _) y) l
      exact Nat.add_le_add t (ih (Reach.next h l) y)

def callRecord (D L : Nat) (base : Input) (m : Program) :=
  traceCalls (driver (cutoffLoss (wideGap D L))) (answersOf m) (cap (D^10) base) base

def trafficDegree (m : Program) (L : Nat) := 11 + feePower m (L+L+16)

theorem totalBill (m : Program) (pos : 0 < D) (start : base.maps = [])
    (cc : cap (D^10) base ≤ 2*D^11) (z : sizeFits base D L) :
    PolyAt D (2*feeFactor m) (trafficDegree m L) (charge m (callRecord D L base m).fst) := by
  have t := billBound (base := base) (a := answersOf m) m (cap (D^10) base)
    (feeFactor m * D^feePower m (L+L+16))
    (fun q h lt ask => feeBound m pos (z _ q h lt ask)) (cap (D^10) base)
    Reach.init (by rw [start,List.length_nil,Nat.zero_add]; exact Nat.le_refl _)
  exact atLess (atTimes (show PolyAt D 2 11 _ from cc)
    (show PolyAt D (feeFactor m) (feePower m (L+L+16)) _ from Nat.le_refl _)) t
#print axioms traceFinal
#print axioms billBound
#print axioms totalBill
end SatReview.Gen.Hist
