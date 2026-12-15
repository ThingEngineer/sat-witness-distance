import ClassSolver
namespace SatReview.Gen.Hist
open Names
variable {D k : Nat} {d : Input}
def restrictedPacket (d : Input) := putCNF (classQuery d) []

theorem restrictedPacketBound (p : 0 < D) (z : (owners d).length ≤ D^k) :
    PolyAt D 46 (k+k) ((restrictedPacket d).length+1) := by
  have a := atLess (atPower D k) z
  have b := atPlus a (atConst p 3 k)
  have c := atPlus (atTimes b (atConst p 3 0)) (atConst p 2 k)
  have l := atLess (atFactor 3 a) (classCount d)
  have m := atPlus (atTimes c l) (atConst p 1 (k+k))
  have e := atDegree p (atPlus a (atConst p 1 k)) (Nat.le_add_right k k)
  exact atPlus (atLess (atPlus e m) (cnfMaximum _ (classWidth _ (restrictedQuery d)))) (atConst p 1 (k+k))

def restrictedOracleCharge (m : Program) (d : Input) :=
  ((restrictedPacket d).length+1) + fuel m (restrictedPacket d) + (owners d).length

theorem restrictedFeeBound (m : Program) (p : 0 < D) (z : (owners d).length ≤ D^k) :
    PolyAt D (feeFactor m) (feePower m k) (restrictedOracleCharge m d) := by
  have u := restrictedPacketBound p z
  have f := atFactor m.clock.factor (powersAt u m.clock.power)
  have l := Nat.le_add_right (k+k) ((k+k)*m.clock.power)
  exact atPlus (atPlus (atDegree p u l) (atDegree p f (Nat.le_add_left _ _)))
    (atDegree p (atLess (atPower D k) z) (Nat.le_trans (Nat.le_add_right _ _) l))

variable {D L : Nat} {base d : Input} {p : Rule} {a : Answers}

def restrictedCharge (m : Program) : List Input → Nat
  | [] => 0
  | d :: ds => restrictedOracleCharge m d + restrictedCharge m ds

theorem restrictedBillBound (m : Program) (limit rate : Nat)
    (ok : ∀ q, Reach p a base q → q.maps.length < limit → threshold q ≤ q.limit →
      restrictedOracleCharge m q ≤ rate)
    (k : Nat) (h : Reach p a base d) (r : d.maps.length + k ≤ limit) :
    restrictedCharge m (traceCalls p a k d).fst ≤ k*rate := by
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

def restrictedCallRecord (D L : Nat) (base : Input) (m : Program) :=
  traceCalls (driver (cutoffLoss (wideGap D L))) (classAnswer m) (cap (D^10) base) base

theorem restrictedTotalBill (m : Program) (pos : 0 < D) (start : base.maps = [])
    (cc : cap (D^10) base ≤ 2*D^11) (z : sizeFits base D L) :
    PolyAt D (2*feeFactor m) (trafficDegree m L) (restrictedCharge m (restrictedCallRecord D L base m).fst) := by
  have t := restrictedBillBound (base := base) (a := classAnswer m) m (cap (D^10) base)
    (feeFactor m * D^feePower m (L+L+16))
    (fun q h lt ask => restrictedFeeBound m pos (z _ q h lt ask)) (cap (D^10) base)
    Reach.init (by rw [start,List.length_nil,Nat.zero_add]; exact Nat.le_refl _)
  exact atLess (atTimes (show PolyAt D 2 11 _ from cc)
    (show PolyAt D (feeFactor m) (feePower m (L+L+16)) _ from Nat.le_refl _)) t

variable {n s L : Nat} {b : Block} {α : Exponent}

def restrictedTranscript (s L : Nat) (b : Block) (g : CNF n) (m : Program) :=
  restrictedCallRecord (scaleFor s g) L (initialWide s b g) m

theorem restrictedRecordedSolve (g : CNF n) (m : Program) :
    extract (restrictedTranscript s L b g m).snd (expanded g (parameters s b g)) =
      classSolve s L b g m := by
  unfold restrictedTranscript restrictedCallRecord
  rw [traceFinal]
  rfl

theorem restrictedTrafficBound (F : DeterministicFamily α s L b) (g : CNF n) (m : Program) :
    restrictedCharge m (restrictedTranscript s L b g m).fst ≤ (trafficClock s L m).bound (putCNF g []).length := by
  have t := restrictedTotalBill (base := initialWide s b g) m (powerPositive (powPos s) (heightFor s g)) rfl (F.calls n g)
    (F.variables n g)
  have l := Nat.le_trans (F.linearScale n g)
    (Nat.mul_le_mul_left _ (Nat.le_trans (inputMinimum g) (Nat.le_succ _)))
  have r := Nat.pow_le_pow_of_le_left l (trafficDegree m L)
  rw [powerTimes] at r
  have a := Nat.mul_le_mul_left (2*feeFactor m) r
  rw [← Rank.reassoc] at a
  exact Nat.le_trans t a


#print axioms restrictedPacketBound
#print axioms restrictedFeeBound
#print axioms restrictedBillBound
#print axioms restrictedTotalBill
#print axioms restrictedRecordedSolve
#print axioms restrictedTrafficBound
end SatReview.Gen.Hist
