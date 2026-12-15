import StartSpec
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def labelSteps := fun (_ : Nat) (acc : Bus) => seqB label fun x => Gen.done (x::acc)
def labelTrace (e : Nat) := (stepLog (p:=labelSteps) (x:=[]) (n:=e)
  (fun _ _ => seqLog labelLog (fun _ => unitLog _)) 1).gates

theorem nameTrace (e : Nat) : labelTrace e = labels e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    have t : labelTrace (e+1) = labelTrace e ++ [Gate.alloc (plain (allocBits e).next)] := rfl
    rw [t,ih,(bitsInfo e (fun _ => false)).left,labels]

theorem allocTrace (e : Nat) :
    (allocLog e 1).gates = labels e ++ [Gate.alloc (plain (e+1)),Gate.alloc (plain (e+2))] := by
  have h : (allocLog e 1).gates = labelTrace e ++
      [Gate.alloc (plain (allocBits e).next),Gate.alloc (plain ((allocBits e).next+1))] := rfl
  rw [h,nameTrace,(bitsInfo e (fun _ => false)).left]

theorem lowGet (xs ys : Bus) (j : Nat) (d u : Wire) (h : j < xs.length) :
    (xs++ys).getD j d = xs.getD j u := by
  induction xs generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a xs ih =>
    cases j
    · rfl
    · exact ih _ (Nat.lt_of_succ_lt_succ h)

theorem highGet (xs ys : Bus) (j : Nat) (d : Wire) :
    (xs++ys).getD (xs.length+j) d = ys.getD j d := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_add]; rfl
  | cons a xs ih => rw [List.length_cons,Nat.succ_add]; exact ih

theorem headRank (e : Nat) : rankWire e 0 = R := rfl
theorem middleRank {e j : Nat} (h : j < e) : rankWire e (j+1) = plain (j+1) := by
  have l : j+1 < (rankBus e).length := by rw [rankLength]; exact Nat.succ_lt_succ h
  rw [rankWire,extended,lowGet _ _ _ _ R l]
  exact bitsAt e [] j h

theorem highRank (e j : Nat) : rankWire e (e+1+j) = plain (e+1) := by
  have u := highGet (rankBus e) [(constants e).zero,(constants e).zero] j (plain (e+1))
  rw [rankLength,constantsAt] at u
  rw [rankWire,extended,constantsAt,u]
  cases j with
  | zero => rfl
  | succ k => cases k <;> rfl
#print axioms nameTrace
#print axioms allocTrace
#print axioms lowGet
#print axioms highGet
#print axioms headRank
#print axioms middleRank
#print axioms highRank
end SatReview.Gen.Hist.VM.Start
