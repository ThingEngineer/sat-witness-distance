import DispatchExit
namespace SatReview.Gen.Hist.VM.Dispatch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def fee := together (lin 1 2) (accounts hit.clock)
theorem shorter (x z j w : Bits) (b : Bool) :
    (VM.pack (pending x z j w)).length ≤ (VM.pack (pending x z j (b::w))).length := by
  let f := [x,[],z,j,[]]
  have u : (VM.pack (f++(w::VM.zeros 5))).length ≤ (VM.pack (f++((b::w)::VM.zeros 5))).length := by
    rw [packPlus,packPlus,frameCost w,frameCost (b::w),List.length_cons]
    exact Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_succ _))) _) _
  exact u
theorem reply (x z v : Bits) (j : Nat) :
    let s := pending x z (tally j) v
    Route Dispatch.finish ⟨0,s⟩ (fee.clock.bound (VM.pack s).length)
      (trialReturn Dispatch.finish 6 j x (Enclose.decode z v)) := by
  let k := tally j
  have l := pull5 (show At Dispatch.finish 0 (.take 5 25 1 2) from rfl) x [] z k [] v (VM.zeros 5)
  have a := fee.covers (VM.pack (pending x z k v)).length
  rw [Nat.one_mul] at a
  have t := Bypass.component (r:=pending x z k v) (x:=v) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  cases v with
  | nil => exact l.weaken (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)) (Nat.le_add_right _ _)) a)
  | cons d w =>
    cases d with
    | false =>
      have p := (l.join (Dispatch.discard x z k w))
      have u := Nat.le_trans (Nat.succ_le_succ t) (Nat.le_succ _)
      rw [Nat.add_comm 1] at p
      exact p.weaken (Nat.le_trans (Nat.le_trans u (Nat.le_add_right _ _)) a)
    | true =>
      have p := l.join (success x z k w)
      have u := monotoneClock hit.clock (shorter x z k w true)
      rw [Nat.add_comm _ 1,← Nat.add_assoc] at p
      exact p.weaken (Nat.le_trans (Nat.add_le_add (Nat.le_add_left 2 _) u) a)
#print axioms shorter
#print axioms reply
end SatReview.Gen.Hist.VM.Dispatch
