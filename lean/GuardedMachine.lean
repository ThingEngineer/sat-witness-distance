import GuardedChoice
namespace SatReview.Gen.Hist.VM.Guarded
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def condition {f : Bits → Nat} (c : Calc f) := Active.under 15 (flag c)
def device {f : Bits → Nat} (c : Calc f) (p : Piece) :=
  Flow.join (condition c) (choice p)
theorem prior {f : Bits → Nat} (c : Calc f) (h : Head) (t : Nat) (s : Bits)
    (v : HistoryState) (r : Bank) :
    Executes (condition c) (Active.bank h t s v r)
      (checked h t s v (test (f h.y) v.snd) r) :=
  Active.localRun (flagOk c h.y v r) (arena (context h t s))
def machine (q : Chance) (m : Program) := device (getAddr (Schedule.params q m)) (Active.cycle q m)
theorem step {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (v : HistoryState) (x j z s : Bits) (r : Bank)
    (p : threshold (instanceAt q g) ≤ v.snd →
      let t := blockWidthFor q m (instanceAt q g)
      let a : Head := ⟨x,putCNF g [],z,j⟩
      Active.RunsOn (Active.cycle q m) (Active.bank a t s v r)
        (Active.bank (replace a (z.drop t)) t s (chooseNext q m (instanceAt q g) v (z.take t)) r)) :
    let base := instanceAt q g
    let t := blockWidthFor q m base
    let a : Head := ⟨x,putCNF g [],z,j⟩
    Executes (machine q m) (Active.bank a t s v r)
      (Active.bank (replace a (z.drop t)) t s (chooseNext q m base v (z.take t)) r) := by
  let base := instanceAt q g
  let t := blockWidthFor q m base
  let a : Head := ⟨x,putCNF g [],z,j⟩
  have u := prior (getAddr (Schedule.params q m)) a t s v r
  have e : addr (Schedule.params q m) a.y = base.r := Query.addressExact g q m
  rw [e] at u
  apply Flow.link u
  apply branchOk
  cases b : test base.r v.snd with
  | true => exact p ((criterion _ _).mp b)
  | false =>
    have f : ¬ threshold base ≤ v.snd := fun l => Bool.noConfusion (b.symm.trans ((criterion _ _).mpr l))
    rw [chooseNext,if_neg f]
    exact skipOk a t s v r
#print axioms prior
#print axioms step
end SatReview.Gen.Hist.VM.Guarded
