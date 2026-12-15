import StartMiddle
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
theorem extraRoom {e d : Nat} (h : ceiling e ≤ d) : e ≤ d := by
  have u := Nat.mul_le_mul_right e (by decide : 1 ≤ 2)
  rw [Nat.one_mul] at u
  exact Nat.le_trans u (Nat.le_trans (Nat.le_succ _)
    (earlier (earlier (earlier (baseRoom h)))))

theorem repeated {d e : Nat} (h : ceiling e ≤ d) (g s u : Bits) (v : Nat) (r : Bank)
    (j : Nat) (l : j ≤ e) (m : Bits) :
    Forge.Walk d 13 middle j (during e v 0 g s u (markers j m) r)
      (during e v j g s u m r) := by
  induction j generalizing m with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    rw [← markersSucc]
    exact (ih (Nat.le_of_succ_le l) (true::m)).append (middleOk h l g s u m v r)

def runRank := prime ;; each 13 middle

theorem rankLoop {d e : Nat} (h : ceiling e ≤ d) (g s u : Bits) (v : Nat) (r : Bank) :
    Good d runRank (rowState e v 0 g R (unary 1 s::u::markers e [false]::r))
      (during e v e g s u [] r) := by
  have p := firstOk h g s u (markers e [false]) v r
  let x := headCells e v (e+1) g (plain (e+1)) ++ [unary (e+1) s,u]
  have b := repeated h g s u v r e (Nat.le_refl _) [false]
  exact p.next (Forge.Walk.exit x [] r b (extraRoom h))

def pad := tick ;; tick
theorem padOk {d e : Nat} (h : ceiling e ≤ d) (g : Bits) (v : Nat) (r : Bank) :
    Good d pad (rowState e v (e+1) g (plain (e+1)) r)
      (rowState e v (widthOf e) g (plain (e+1)) r) := by
  have a := tickOk h v (e+1) (Nat.le_succ _) g r
  have b := tickOk h v (e+2) (Nat.le_refl _) g r
  have t : rankWire e (e+1) = plain (e+1) := highRank e 0
  rw [t] at a
  rw [highRank e 1] at b
  exact a.next b
#print axioms extraRoom
#print axioms repeated
#print axioms rankLoop
#print axioms padOk
end SatReview.Gen.Hist.VM.Start
