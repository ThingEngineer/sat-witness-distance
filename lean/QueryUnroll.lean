import QueryHorner
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
variable (h k b y : Bits) (r : Bank)
theorem signRun (v : Bool) (t : Bits) :
    Route expandCode ⟨0,buf (v::t) h k b 0 y r⟩ 3 ⟨4,buf t h k b 0 (true::v::y) r⟩ := by
  have a := take0 (show At expandCode 0 (.take 0 15 1 2) from rfl)
    (v::t) (h::k::b::[]::[]::[]::y::r)
  have e := push7 (show At expandCode 3 (.put 7 true 4) from rfl)
    t h k b [] [] [] (v::y) r
  cases v with
  | false => exact (a.join (push7 (show At expandCode 1 (.put 7 false 3) from rfl) _ _ _ _ _ _ _ _ _)).join e
  | true => exact (a.join (push7 (show At expandCode 2 (.put 7 true 3) from rfl) _ _ _ _ _ _ _ _ _)).join e

def fieldFee (D : Nat) := 3 + digitTime D * D + 1 + (2*D+1) + 1
theorem unroll (i : Nat) (v : Bool) (t : Bits) (D : Nat) (l : i ≤ D) :
    Route expandCode ⟨0,buf (compactField i v t) h k b 0 y r⟩ (fieldFee D)
      ⟨0,buf t h k b 0 (field i v y) r⟩ := by
  have eq := digitsVal (Nat.le_refl i)
  have u := foldDigits h k b (true::v::y) r (digits i i) (false::t) D (Nat.le_trans (Nat.le_of_eq eq) l)
  rw [eq] at u
  have w := (signRun h k b y r v _).join u
  have z := w.join (take0 (show At expandCode 4 (.take 0 12 12 5) from rfl)
    (false::t) (h::k::b::tally i::[]::[]::(true::v::y)::r))
  have a := (stashRun ⟨t,h,k,b⟩ i 0 0 (true::v::y) r).atPC stashHere
  have o := pull6 (show At expandCode 14 (.take 6 0 0 0) from rfl) t h k b [] [] [] (field i v y::r)
  have bound := bitsBound (Nat.lt_of_le_of_lt l (Walsh.expLarge D)) i
  exact ((z.join a).join o).weaken (Nat.succ_le_succ (Nat.add_le_add
    (Nat.succ_le_succ (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) 3)) (timesOrder l 2)))
#print axioms signRun
#print axioms unroll
end SatReview.Gen.Hist.VM.Query
